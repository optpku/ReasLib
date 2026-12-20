/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A bounded distance on the real line

The function `realNonstandardDist` transforms the usual distance `|x - y|` by
`t ↦ t / (1 + t)`. The transformed distance is nonnegative, symmetric, zero on
the diagonal, and strictly below one. It satisfies the triangle inequality.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 7, Section 7.1.
-/

@[expose] public section

/-- The bounded rational transform of the standard real distance is |x - y| / (|x - y| + 1). -/
noncomputable def realNonstandardDist (x y : ℝ) : ℝ :=
  |x - y| / (|x - y| + 1)

/-- The bounded rational distance is nonnegative, vanishes on the diagonal, is symmetric,
satisfies the triangle inequality, and is strictly less than one. -/
lemma realNonstandardDist_metric_axioms :
    (∀ x y, 0 ≤ realNonstandardDist x y) ∧
      (∀ x, realNonstandardDist x x = 0) ∧
      (∀ x y, realNonstandardDist x y = realNonstandardDist y x) ∧
      (∀ x y z, realNonstandardDist x z ≤
        realNonstandardDist x y + realNonstandardDist y z) ∧
      (∀ x y, realNonstandardDist x y < 1) := by
  refine ⟨?nonneg, ?diag, ?symm, ?tri, ?lt1⟩
  · intro x y
    have hnum : 0 ≤ |x - y| := abs_nonneg _
    have hden : 0 ≤ |x - y| + 1 := by nlinarith
    exact div_nonneg hnum hden
  · intro x
    simp [realNonstandardDist]
  · intro x y
    simp [realNonstandardDist, abs_sub_comm]
  · intro x y z
    -- Auxiliary monotonicity of `t ↦ t / (t + 1)` on nonnegative reals.
    have phi_mono :
        ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ b →
          a / (a + 1) ≤ b / (b + 1) := by
      intro a b ha hb hab
      have ha1 : a + 1 ≠ 0 := by linarith
      have hb1 : b + 1 ≠ 0 := by linarith
      have hmul : a * (b + 1) ≤ b * (a + 1) := by nlinarith
      field_simp [ha1, hb1]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
    -- Algebraic subadditivity `φ (a + b) ≤ φ a + φ b` for nonnegative `a b`.
    have phi_sub :
        ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
          (a + b) / (a + b + 1) ≤ a / (a + 1) + b / (b + 1) := by
      intro a b ha hb
      have hne1 : a + 1 ≠ 0 := by nlinarith
      have hne2 : b + 1 ≠ 0 := by nlinarith
      have hne3 : a + b + 1 ≠ 0 := by nlinarith
      have hcalc :
          0 ≤ a / (a + 1) + b / (b + 1) - (a + b) / (a + b + 1) := by
        field_simp [hne1, hne2, hne3]
        ring_nf
        nlinarith [ha, hb]
      linarith
    have hxz_le : |x - z| ≤ |x - y| + |y - z| := abs_sub_le _ _ _
    have hxz_nonneg : 0 ≤ |x - z| := abs_nonneg _
    have hsum_nonneg :
        0 ≤ |x - y| + |y - z| := by
      nlinarith [abs_nonneg (x - y), abs_nonneg (y - z)]
    have h1 :
        realNonstandardDist x z ≤
          (|x - y| + |y - z|) / (|x - y| + |y - z| + 1) := by
      simpa [realNonstandardDist] using
        (phi_mono (a := |x - z|) (b := |x - y| + |y - z|)
          hxz_nonneg hsum_nonneg hxz_le)
    have h2 :
        (|x - y| + |y - z|) / (|x - y| + |y - z| + 1) ≤
          realNonstandardDist x y + realNonstandardDist y z := by
      have hxy_nonneg : 0 ≤ |x - y| := abs_nonneg _
      have hyz_nonneg : 0 ≤ |y - z| := abs_nonneg _
      simpa [realNonstandardDist] using
        (phi_sub (a := |x - y|) (b := |y - z|) hxy_nonneg hyz_nonneg)
    exact h1.trans h2
  · intro x y
    have hpos : 0 < |x - y| + 1 := by nlinarith [abs_nonneg (x - y)]
    have hlt : |x - y| < |x - y| + 1 := by linarith
    have h := (div_lt_one hpos).2 hlt
    simpa [realNonstandardDist] using h

end
