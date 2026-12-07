import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-!
Cross-commitment multiproof identities in the style of Dankrad Feist's Verkle batching.

Each opening is an equality `f_i - y_i = q_i * (X - z_i)` in a commutative ring.
Weights `w` (in particular successive powers of a random `r`) combine those
equalities. A single random challenge `t` turns the combination into one
evaluation check. The group-element cost of the batched proof is the constant
pair `(D, π)`, counted here as `2`, against `2 * m` scalars from `m` separate
KZG openings once `m ≥ 2`.
-/

namespace VerifiedVerkle.MultiproofCrossLevelBatch

/-- A single opening at challenge `t`, rearranged so the quotient meets `z`. -/
theorem single_quotient_at_t {R : Type*} [CommRing R] (f_t y q_t t z : R)
    (h : f_t - y = q_t * (t - z)) : q_t * t - (f_t - y) = q_t * z := by
  rw [h]
  ring

/-- Two openings at the same point `z`, batched by a weight `r`. -/
theorem two_opening_same_z_batch {R : Type*} [CommRing R]
    (f0 y0 q0 f1 y1 q1 X z r : R)
    (h0 : f0 - y0 = q0 * (X - z)) (h1 : f1 - y1 = q1 * (X - z)) :
    (f0 - y0) + r * (f1 - y1) = (q0 + r * q1) * (X - z) := by
  rw [h0, h1]
  ring

/-- Weighted sum of `m` openings at one challenge `t`. -/
theorem finset_m_opening_eval_check {R : Type*} [CommRing R] {m : ℕ}
    (f_t y q_t w z : Fin m → R) (t : R)
    (h : ∀ i : Fin m, f_t i - y i = q_t i * (t - z i)) :
    ∑ i : Fin m, w i * (f_t i - y i) = ∑ i : Fin m, w i * q_t i * (t - z i) := by
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [h i]
  ring

/-- Two group elements in `(D, π)` are strictly fewer than `2 * m` once `m ≥ 2`. -/
theorem multiproof_constant_group_proof_overhead (m : Nat) (hm : 2 ≤ m) : 2 < 2 * m := by
  omega

/-- Evaluating the opening identity at the claimed point `z` forces `f_z = y`. -/
theorem two_challenge_t_unfolds_quotient {R : Type*} [CommRing R]
    (f_z y q_z z : R) (h : f_z - y = q_z * (z - z)) : f_z = y := by
  rw [← sub_eq_zero]
  rw [h]
  ring

end VerifiedVerkle.MultiproofCrossLevelBatch
