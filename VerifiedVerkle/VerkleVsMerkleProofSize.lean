import Mathlib.Tactic.Linarith

/-!
Proof-element counts for a depth-`d` opening.

A naive arity-`k` Merkle proof carries `k - 1` sibling hashes at each of `d` levels.
A binary Merkle proof of bit-width `w` carries `w` hashes at each of `d` levels.
A Verkle multiproof carries one inner commitment on each of the `d - 1` levels below
the root, plus a constant-size opening (the `+ 2`).
-/

namespace VerifiedVerkle.VerkleVsMerkleProofSize

/-- Sibling hashes in a depth-`d` arity-`k` Merkle proof. -/
def wideMerkleElems (k d : Nat) : Nat := (k - 1) * d

/-- Hashes in a depth-`d` binary Merkle proof of width parameter `w`. -/
def binMerkleElems (w d : Nat) : Nat := w * d

/-- Inner commitments plus a constant-size multiproof, `d + 2` elements. -/
def verkleElems (d : Nat) : Nat := d + 2

/-- For `k ≥ 4` and `d ≥ 2`, a Verkle multiproof is strictly smaller than a wide Merkle proof. -/
theorem verkle_beats_wide_merkle (k d : Nat) (hk : 4 ≤ k) (hd : 2 ≤ d) :
    verkleElems d < wideMerkleElems k d := by
  dsimp [verkleElems, wideMerkleElems]
  have hk' : k = (k - 4) + 4 := by omega
  generalize k - 4 = t at hk'
  subst hk'
  have hsub : (t + 4) - 1 = t + 3 := by omega
  rw [hsub]
  nlinarith

/-- For `w ≥ 3` and `d ≥ 2`, a Verkle multiproof is strictly smaller than a binary Merkle proof. -/
theorem verkle_beats_binary_merkle (w d : Nat) (hw : 3 ≤ w) (hd : 2 ≤ d) :
    verkleElems d < binMerkleElems w d := by
  dsimp [verkleElems, binMerkleElems]
  nlinarith

/-- Without a polynomial commitment, a 256-ary Merkle proof is larger than the binary
proof of the same depth (`w = 8`). -/
theorem wide_merkle_worse_than_binary_merkle (d : Nat) (hd : 1 ≤ d) :
    binMerkleElems 8 d < wideMerkleElems 256 d := by
  dsimp [binMerkleElems, wideMerkleElems]
  omega

/-- At Ethereum scale `k = 256`, `w = 8`, `d = 4`: Verkle has 6 elements, binary Merkle
has 32, and a naive 256-ary Merkle proof has 1020. -/
theorem concrete_2pow32_comparison :
    verkleElems 4 = 6 ∧ binMerkleElems 8 4 = 32 ∧ wideMerkleElems 256 4 = 1020 ∧
      6 < 32 ∧ 32 < 1020 := by
  decide

/-- `m` leaves that share one root: Verkle pays `d - 1` inner commitments per leaf plus
one constant opening, which stays below `m` separate binary proofs. -/
theorem batch_m_leaves_verkle_sublinear (w d m : Nat) (hw : 2 ≤ w) (hd : 2 ≤ d) (hm : 1 ≤ m) :
    m * (d - 1) + 2 < m * (w * d) := by
  have hd' : d = (d - 2) + 2 := by omega
  generalize d - 2 = t at hd'
  subst hd'
  have hsub : t + 2 - 1 = t + 1 := by omega
  rw [hsub]
  have hstep : t + 3 < w * (t + 2) := by nlinarith
  have htwo : 2 ≤ m * 2 := by nlinarith
  have hle : m * (t + 1) + 2 ≤ m * (t + 3) := by
    have hpad : m * (t + 1) + 2 ≤ m * (t + 1) + m * 2 := Nat.add_le_add_left htwo (m * (t + 1))
    have hsum : m * (t + 1) + m * 2 = m * (t + 3) := by
      rw [← Nat.mul_add]
    exact hpad.trans (Nat.le_of_eq hsum)
  have hlt : m * (t + 3) < m * (w * (t + 2)) :=
    Nat.mul_lt_mul_of_pos_left hstep (by omega : 0 < m)
  exact Nat.lt_of_le_of_lt hle hlt

end VerifiedVerkle.VerkleVsMerkleProofSize
