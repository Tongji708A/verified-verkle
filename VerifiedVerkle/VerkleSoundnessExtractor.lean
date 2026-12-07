import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

/-!
Adaptive multiproof soundness for a same-index batch.

If the Fiat–Shamir challenge `r` is sampled before the claimed openings `yᵢ`,
an attacker can shift both openings so the batched quotient identity still holds.
Two distinct challenges on a fixed opening pair extract both errors, and a stem
marker separates leaf encodings from inner-node encodings.
-/

namespace VerifiedVerkle.VerkleSoundnessExtractor

/-- Choosing `y₀' = y₀ + r · δ` and `y₁' = y₁ - δ` after the batch challenge `r`
preserves the same-index quotient identity
`(f₀ - y₀') + r · (f₁ - y₁') = (q₀ + r · q₁) · (X - z)`. -/
theorem unhashed_y_adaptive_multiproof_forgery
    {R : Type} [CommRing R]
    (f0 y0 q0 f1 y1 q1 X z r delta : R)
    (h0 : f0 - y0 = q0 * (X - z))
    (h1 : f1 - y1 = q1 * (X - z)) :
    (f0 - (y0 + r * delta)) + r * (f1 - (y1 - delta)) =
      (q0 + r * q1) * (X - z) := by
  calc
    (f0 - (y0 + r * delta)) + r * (f1 - (y1 - delta))
        = (f0 - y0) + r * (f1 - y1) := by ring
    _ = q0 * (X - z) + r * (q1 * (X - z)) := by rw [h0, h1]
    _ = (q0 + r * q1) * (X - z) := by ring

/-- Explicit integer witness: `r = 7`, `δ = 100` yields `y₀' = y₀ + 700 ≠ y₀`
while the batched quotient check still succeeds. -/
theorem concrete_int_multiproof_forgery :
    ((10 : ℤ) - (4 + 7 * 100)) + 7 * (8 - (2 - 100)) = (3 + 7 * 3) * ((5 : ℤ) - 3) ∧
      (4 : ℤ) + 7 * 100 = 4 + 700 ∧
      (4 : ℤ) + 700 ≠ 4 ∧
      (10 : ℤ) - 4 = 3 * ((5 : ℤ) - 3) ∧
      (8 : ℤ) - 2 = 3 * ((5 : ℤ) - 3) := by
  decide

/-- Two batch challenges on a fixed opening pair, evaluated at `X = z` where
`z - z = 0`, extract both errors once `r₁ - r₂` is invertible. -/
theorem fixed_y_two_challenge_r_extracts_both
    {R : Type} [CommRing R]
    (z e0 e1 r1 r2 inv : R)
    (h1 : e0 + r1 * e1 = 0)
    (h2 : e0 + r2 * e1 = 0)
    (hinv : (r1 - r2) * inv = 1) :
    e0 = 0 ∧ e1 = 0 := by
  have hdiff : (r1 - r2) * e1 = z - z := by
    have hzz : z - z = 0 := sub_self z
    calc
      (r1 - r2) * e1 = (e0 + r1 * e1) - (e0 + r2 * e1) := by ring
      _ = 0 - 0 := by rw [h1, h2]
      _ = 0 := by ring
      _ = z - z := by rw [hzz]
  have he1 : e1 = 0 := by
    calc
      e1 = ((r1 - r2) * inv) * e1 := by rw [hinv]; ring
      _ = inv * ((r1 - r2) * e1) := by ring
      _ = inv * (z - z) := by rw [hdiff]
      _ = inv * 0 := by rw [sub_self z]
      _ = 0 := by ring
  refine ⟨?_, he1⟩
  calc
    e0 = e0 + r1 * e1 := by rw [he1]; ring
    _ = 0 := h1

/-- Leaf payloads carry marker `1` and inner nodes carry marker `0`, so a stem
cannot be read as both a leaf and an inner node. -/
def encodeLeaf {S V : Type} (stem : S) (val : V) : Nat × S × V :=
  (1, stem, val)

/-- Inner-node encoding: marker `0`, the stem, and the child commitment. -/
def encodeInner {S V : Type} (stem : S) (child : V) : Nat × S × V :=
  (0, stem, child)

theorem injective_stem_marker_blocks_prefix_collision
    {S V : Type} (s s' : S) (v c : V) :
    encodeLeaf s v ≠ encodeInner s' c := by
  intro h
  have hfst : (encodeLeaf s v).1 = (encodeInner s' c).1 := congrArg Prod.fst h
  simp [encodeLeaf, encodeInner] at hfst

end VerifiedVerkle.VerkleSoundnessExtractor
