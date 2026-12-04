/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Constraints.StrictComplementarity
public import ReasLib.Optimization.NonnegativeOrthant.CriticalPoint
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Strict complementarity on the nonnegative orthant

`NonnegativeOrthant.StrictComplementarity` specializes active-set strict
complementarity to coordinate constraints. It requires the objective gradient to
have a strictly positive component at each zero coordinate. At an orthant
critical point, failure of this condition is equivalent to the existence of a
coordinate where both the point and its gradient vanish.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 9.
-/

public section

noncomputable section

namespace NonnegativeOrthant

variable {n : ℕ}

/-- Strict complementarity for a nonnegative-orthant problem requires the
gradient of `J` at `f` to be strictly positive in every zero coordinate of `f`. -/
abbrev StrictComplementarity
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n)) : Prop :=
  ActiveSet.StrictComplementarity (fun i x ↦ x i) f (fun i ↦ gradient J f i)

/-- `StrictComplementarity J f` is equivalent to the coordinatewise condition
`f i = 0 → 0 < gradient J f i`. -/
theorem strictComplementarity_iff
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n)) :
    StrictComplementarity J f ↔
      ∀ i : Fin n, f i = 0 → 0 < gradient J f i := by
  -- Specialize the active-set equivalence to the orthant constraints `x ↦ x i`.
  simpa [StrictComplementarity] using
    (ActiveSet.strictComplementarity_iff
      (fun i x ↦ x i) f (fun i ↦ gradient J f i))

/-- Under strict complementarity, any zero coordinate of `f` has strictly
positive gradient. -/
theorem pos_of_eq_zero
    {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n)}
    (hsc : StrictComplementarity J f)
    {i : Fin n}
    (hi : f i = 0) :
    0 < gradient J f i := by
  -- Convert strict complementarity to its coordinatewise form and apply it at `i`.
  exact ((strictComplementarity_iff J f).mp hsc) i hi

variable {J : EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n)}

/-- At a nonnegative-orthant critical point, strict complementarity fails
exactly when the gradient component at some active index vanishes. -/
theorem not_strictComplementarity_iff_exists_zero_active_gradient
    (hcrit : IsCriticalPoint J f) :
    ¬ StrictComplementarity J f ↔
      ∃ i : Fin n, i ∈ ActiveSet.active (fun j g ↦ g j) f ∧ gradient J f i = 0 :=
  ActiveSet.not_strictComplementarity_iff_exists_zero_active_multiplier
    (c := fun j g ↦ g j) (f := f) (μ := fun i ↦ gradient J f i)
    (fun i _ ↦ hcrit.gradientNonneg i)

/-- Under `IsCriticalPoint J f`, failure of strict complementarity is witnessed
by a coordinate where both `f` and `gradient J f` vanish. -/
theorem exists_zero_coord_and_gradient_of_not_strictComplementarity
    (hcrit : IsCriticalPoint J f) (hnot : ¬ StrictComplementarity J f) :
    ∃ i : Fin n, f i = 0 ∧ gradient J f i = 0 := by
  obtain ⟨i, hi, hgrad⟩ :=
    (not_strictComplementarity_iff_exists_zero_active_gradient hcrit).mp hnot
  exact ⟨i, (ActiveSet.mem_active (fun j g ↦ g j) f i).1 hi, hgrad⟩

/-- A coordinate with `f i = 0` and `gradient J f i = 0` rules out strict
complementarity. -/
theorem not_strictComplementarity_of_zero_coord_and_gradient
    (hzero : ∃ i : Fin n, f i = 0 ∧ gradient J f i = 0) :
    ¬ StrictComplementarity J f := by
  rintro hsc
  rcases hzero with ⟨i, hfi, hgrad⟩
  have hpos : 0 < gradient J f i := pos_of_eq_zero hsc hfi
  simp [hgrad] at hpos

/-- Under `IsCriticalPoint J f`, degeneracy is equivalent to the existence of
a coordinate `i` with `f i = 0` and `gradient J f i = 0`. -/
theorem not_strictComplementarity_iff_exists_zero_coord_and_gradient
    (hcrit : IsCriticalPoint J f) :
    ¬ StrictComplementarity J f ↔
      ∃ i : Fin n, f i = 0 ∧ gradient J f i = 0 :=
  ⟨exists_zero_coord_and_gradient_of_not_strictComplementarity hcrit,
    not_strictComplementarity_of_zero_coord_and_gradient⟩

end NonnegativeOrthant
