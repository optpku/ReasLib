/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Circle.Degree
import ReasLib.Topology.Real.IntegerAvoidance
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed points of circle maps of degree different from one

Let `F` be a real lift of a continuous circle map `f` composed with the
normalized Fourier character. Any integer value of `F t - t` gives a fixed
point of `f`. Over one turn the displacement changes by the degree of `f`
minus one. If that change is nonzero, continuity forces the displacement to
take an integer value.
-/

public section

open scoped ContinuousMap CircleDegree

/-- For a lift `F` of `f ∘ Real.fourierChar`, the Fourier character of `F t - t`
is the value of the quotient map `z ↦ f z / z` at `Real.fourierChar t`. -/
theorem Circle.fourierChar_lift_sub_eq_div
    (f : C(Circle, Circle)) (F : C(ℝ, ℝ))
    (hF : Real.fourierChar ∘ F = f.comp ⟨Real.fourierChar, Real.continuous_fourierChar⟩)
    (t : ℝ) :
    Real.fourierChar (F t - t) = f (Real.fourierChar t) / Real.fourierChar t := by
  have hpoint : Real.fourierChar (F t) = f (Real.fourierChar t) := congrFun hF t
  rw [Real.fourierChar.map_sub_eq_div, hpoint]

/-- If a continuous circle self-map `f` has no fixed point, then the displacement
`F t - t` of a real lift of `f ∘ Real.fourierChar` avoids every integer. -/
theorem Circle.lift_sub_ne_int_of_no_fixed_points
    (f : C(Circle, Circle)) (hno : ∀ z : Circle, f z ≠ z)
    (F : C(ℝ, ℝ))
    (hF : Real.fourierChar ∘ F = f.comp ⟨Real.fourierChar, Real.continuous_fourierChar⟩)
    (t : ℝ) (n : ℤ) :
    F t - t ≠ n := by
  -- An integer value would make the quotient map equal `1`, forcing a fixed point.
  intro hnt
  have hquot :
      f (Real.fourierChar t) / Real.fourierChar t = (1 : Circle) := by
    rw [← Circle.fourierChar_lift_sub_eq_div f F hF t, hnt]
    exact fourierChar_int_eq_one n
  have hfix : f (Real.fourierChar t) = Real.fourierChar t := div_eq_one.1 hquot
  exact hno (Real.fourierChar t) hfix

/-- Every continuous self-map of the circle of degree different from `1` has a fixed point. -/
theorem Circle.exists_fixed_point_of_degree_ne_one
    (f : C(Circle, Circle)) (hf : deg(f) ≠ 1) :
    ∃ z : Circle, Function.IsFixedPt f z := by
  classical
  by_contra hnofix
  have hno (z : Circle) : f z ≠ z := fun hz ↦ hnofix ⟨z, hz⟩
  let c : ℝ := Complex.arg (f 1) / (2 * Real.pi)
  have hc : Real.fourierChar c = f 1 := by
    -- Choose a concrete lift of the basepoint `f 1` using the argument.
    dsimp [c]
    rw [Real.fourierChar_apply']
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by
      positivity
    rw [mul_div_cancel₀ _ h2pi]
    exact Circle.exp_arg (f 1)
  let g : C(ℝ, Circle) := f.comp ⟨Real.fourierChar, Real.continuous_fourierChar⟩
  obtain ⟨F, hF, -⟩ := real_fourierChar_isCoveringMap.existsUnique_continuousMap_lifts g 0 c
    (by simpa [g, Function.comp_apply] using hc)
  have hF0 : F 0 = c := hF.1
  have hFcomp : Real.fourierChar ∘ F = f.comp ⟨Real.fourierChar, Real.continuous_fourierChar⟩ := by
    simpa [g] using hF.2
  have hdeg :
      F 1 - c = (deg(f) : ℝ) :=
    Circle.lift_displacement_eq_degree f hc F hF0 hFcomp
  let d : ℝ → ℝ := fun t ↦ F t - t
  have hd : Continuous d := F.continuous.sub continuous_id
  have havoid : ∀ t : ℝ, ∀ n : ℤ, d t ≠ n := by
    intro t n
    exact Circle.lift_sub_ne_int_of_no_fixed_points f hno F hFcomp t n
  have hstep : d 1 - d 0 = ((deg(f) - 1 : ℤ) : ℝ) := by
    -- The displacement changes by `deg(f) - 1` over a unit turn.
    dsimp [d]
    calc
      (F 1 - 1) - (F 0 - 0) = (F 1 - F 0) - 1 := by ring
      _ = ((deg(f) : ℤ) : ℝ) - 1 := by rw [hF0, hdeg]
      _ = ((deg(f) - 1 : ℤ) : ℝ) := by norm_num
  have hzero : deg(f) - 1 = 0 :=
    Real.int_step_eq_zero_of_avoids_int hd havoid hstep
  exact hf (sub_eq_zero.mp hzero)
