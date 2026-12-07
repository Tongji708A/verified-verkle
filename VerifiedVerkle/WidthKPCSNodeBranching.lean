import Mathlib.Tactic.Linarith

/-!
Width-`k` Verkle trees versus binary Merkle trees.

A width-`k` tree with `k = 2 ^ w` and depth `d` stores `N = k ^ d = 2 ^ (w * d)` leaves.
A binary Merkle tree covering the same leaf set has depth `w * d`. For `w ≥ 2` the Verkle
depth is strictly smaller, and each internal node carries one commitment in place of
`k - 1` sibling hashes.
-/

namespace VerifiedVerkle.WidthKPCSNodeBranching

/-- A full `k`-ary tree of depth `d`, with `k = 2 ^ w`, has `2 ^ (w * d)` leaves. -/
theorem arity_power_leaf_capacity (w d : Nat) : (2 ^ w) ^ d = 2 ^ (w * d) :=
  (Nat.pow_mul 2 w d).symm

/-- For branching width `2 ^ w` with `w ≥ 2`, Verkle depth `d` is strictly below the
binary Merkle depth `w * d` of the same leaf set. -/
theorem verkle_depth_strictly_smaller (w d : Nat) (hw : 2 ≤ w) (hd : 1 ≤ d) : d < w * d := by
  nlinarith

/-- Ethereum-style width `256 = 2 ^ 8` and depth `4` cover `2 ^ 32` leaves, while a
binary tree over the same set has depth `32`. -/
theorem concrete_ethereum_verkle_256_depth : (2 ^ 8) ^ 4 = 2 ^ 32 ∧ 4 < 32 := by
  decide

/-- One node commitment is strictly fewer witnesses than the `k - 1 = 2 ^ w - 1`
sibling hashes of a binary opening, once `w ≥ 2`. -/
theorem per_node_commitment_count_one (w : Nat) (hw : 2 ≤ w) : 1 < 2 ^ w - 1 := by
  have hpow : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw
  have hfour : 4 ≤ 2 ^ w := by simpa using hpow
  omega

/-- Child index and parent index recover the key index: `(idx % k) + k * (idx / k) = idx`. -/
theorem key_index_div_mod_bijection (k idx : Nat) (hk : 0 < k) :
    idx % k + k * (idx / k) = idx := by
  cases k with
  | zero =>
    exact absurd hk (Nat.not_lt_zero 0)
  | succ k =>
    exact Nat.mod_add_div idx (k + 1)

end VerifiedVerkle.WidthKPCSNodeBranching
