/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.Monoid

/-!
# Separate continuity of a rational function

The function `separateContinuityExample` sends `(x, y)` to `xy / (x² + y²)`
away from the origin and takes the value zero at the origin. The module proves
that every one-variable section is continuous on the real line. A section
with fixed coordinate zero is constant, and every other section has a
strictly positive denominator.
-/

/-- The function `f(x,y) = xy / (x^2 + y^2)` for `(x,y) ≠ (0,0)`, and `0` at `(0,0)`. -/
@[expose] public noncomputable def separateContinuityExample : ℝ × ℝ → ℝ :=
  fun p =>
    if p = (0, 0) then 0 else (p.1 * p.2) / (p.1 ^ 2 + p.2 ^ 2)

/-- The separate-continuity function is zero at the origin and equals the rational
expression elsewhere. -/
public theorem separateContinuityExample_apply (p : ℝ × ℝ) :
    separateContinuityExample p =
      if p = (0, 0) then 0 else (p.1 * p.2) / (p.1 ^ 2 + p.2 ^ 2) := rfl

/-- The separate-continuity function agrees everywhere with the totalized rational expression. -/
public theorem separateContinuityExample_eq_rational (p : ℝ × ℝ) :
    separateContinuityExample p = (p.1 * p.2) / (p.1 ^ 2 + p.2 ^ 2) := by
  by_cases hp : p = (0, 0)
  · subst p
    simp [separateContinuityExample]
  · simp [separateContinuityExample, hp]

/-- The section with first coordinate zero is the constant zero function. -/
public lemma separateContinuityExample_section_left_zero :
    (fun y : ℝ => separateContinuityExample (0, y)) = (fun _ => (0 : ℝ)) := by
  funext y
  by_cases hy : y = 0
  · subst hy
    simp [separateContinuityExample]
  · have hxy : (0, y) ≠ (0, 0) := by
      intro hxy
      apply hy
      have h := congrArg Prod.snd hxy
      simpa using h
    simp [separateContinuityExample]

/-- The section with second coordinate zero is the constant zero function. -/
public lemma separateContinuityExample_section_right_zero :
    (fun x : ℝ => separateContinuityExample (x, 0)) = (fun _ => (0 : ℝ)) := by
  funext x
  by_cases hx : x = 0
  · subst hx
    simp [separateContinuityExample]
  · have hxy : (x, 0) ≠ (0, 0) := by
      intro hxy
      apply hx
      have h := congrArg Prod.fst hxy
      simpa using h
    simp [separateContinuityExample]

/-- Each section of the separate-continuity function is continuous on the real line. -/
public theorem continuous_in_each_variable_separateContinuityExample :
    (∀ x : ℝ, Continuous (fun y : ℝ => separateContinuityExample (x, y))) ∧
      (∀ y : ℝ, Continuous (fun x : ℝ => separateContinuityExample (x, y))) := by
  constructor
  · intro x
    by_cases hx : x = 0
    · subst x
      rw [separateContinuityExample_section_left_zero]
      exact continuous_const
    · have hcont : Continuous (fun y : ℝ => (x * y) / (x ^ 2 + y ^ 2)) := by
        have hnum : Continuous (fun y : ℝ => x * y) := by
          simpa using! (continuous_const.mul continuous_id)
        have hpow : Continuous (fun y : ℝ => y ^ 2) := by
          simpa using (continuous_pow 2)
        have hden : Continuous (fun y : ℝ => x ^ 2 + y ^ 2) := by
          simpa using! (continuous_const.add hpow)
        have hdenom : ∀ y : ℝ, x ^ 2 + y ^ 2 ≠ 0 :=
          by
            intro y
            have hxpos : 0 < x ^ 2 := by
              exact sq_pos_of_ne_zero hx
            have hypos : 0 ≤ y ^ 2 := by
              exact sq_nonneg y
            have hsum : 0 < x ^ 2 + y ^ 2 := by
              exact add_pos_of_pos_of_nonneg hxpos hypos
            exact ne_of_gt hsum
        exact Continuous.div hnum hden hdenom
      simpa only [separateContinuityExample_eq_rational] using hcont
  · intro y
    by_cases hy : y = 0
    · subst y
      rw [separateContinuityExample_section_right_zero]
      exact continuous_const
    · have hcont : Continuous (fun x : ℝ => (x * y) / (x ^ 2 + y ^ 2)) := by
        have hnum : Continuous (fun x : ℝ => x * y) := by
          simpa using! (continuous_id.mul continuous_const)
        have hpow : Continuous (fun x : ℝ => x ^ 2) := by
          simpa using (continuous_pow 2)
        have hden : Continuous (fun x : ℝ => x ^ 2 + y ^ 2) := by
          simpa using! (hpow.add continuous_const)
        have hdenom : ∀ x : ℝ, x ^ 2 + y ^ 2 ≠ 0 :=
          by
            intro x
            have hypos : 0 < y ^ 2 := by
              exact sq_pos_of_ne_zero hy
            have hxpos : 0 ≤ x ^ 2 := by
              exact sq_nonneg x
            have hsum : 0 < x ^ 2 + y ^ 2 := by
              exact add_pos_of_nonneg_of_pos hxpos hypos
            exact ne_of_gt hsum
        exact Continuous.div hnum hden hdenom
      simpa only [separateContinuityExample_eq_rational] using hcont
