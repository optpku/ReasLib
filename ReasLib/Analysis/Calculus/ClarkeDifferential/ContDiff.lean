/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ClarkeDifferential
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Clarke differentials of continuously differentiable functions

If a real-valued function is strictly Fréchet differentiable at a point,
its Clarke differential is the singleton containing that derivative.
In particular, for a function that is continuously differentiable at the
point, a continuous linear functional belongs to the Clarke differential
exactly when it equals the Fréchet derivative there.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 14.
-/

public section

open scoped ClarkeDirectionalDerivative ClarkeDifferential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a real scalar field has strict Fréchet derivative `L` at `x`, its Clarke
differential at `x` is the singleton consisting of `L`. -/
theorem HasStrictFDerivAt.clarkeDifferential_eq_singleton
    {f : E → ℝ} {L : StrongDual ℝ E} {x : E} (hstrict : HasStrictFDerivAt f L x) :
    (∂ᶜ f) x = ({L} : Set (StrongDual ℝ E)) := by
  ext ξ
  rw [mem_clarkeDifferential_iff, Set.mem_singleton_iff]
  constructor
  · intro hξ
    ext d
    have hle (v : E) : ξ v ≤ L v := by
      have hv := hξ v
      rw [hstrict.clarkeDirectionalDeriv_eq v] at hv
      exact EReal.coe_le_coe_iff.mp hv
    have hge : L d ≤ ξ d := by
      apply neg_le_neg_iff.mp
      simpa only [map_neg] using hle (-d)
    exact le_antisymm (hle d) hge
  · rintro rfl d
    rw [hstrict.clarkeDirectionalDeriv_eq d]

/-- If a real scalar field is `C¹` at `x`, its Clarke differential at `x` is the singleton
consisting of its Fréchet derivative `fderiv ℝ f x` in the strong dual. -/
theorem clarkeDifferential_eq_singleton_fderiv_of_contDiffAt
    (f : E → ℝ) (x : E) (hf : ContDiffAt ℝ 1 f x) :
    (∂ᶜ f) x =
      ({fderiv ℝ f x} : Set (StrongDual ℝ E)) :=
  (hf.hasStrictFDerivAt one_ne_zero).clarkeDifferential_eq_singleton

/-- For a globally `C¹` scalar field, its Clarke differential at `x` is the singleton
consisting of its Fréchet derivative there. -/
theorem clarkeDifferential_eq_singleton_fderiv_of_contDiff
    (f : E → ℝ) (x : E) (hf : ContDiff ℝ 1 f) :
    (∂ᶜ f) x =
      ({fderiv ℝ f x} : Set (StrongDual ℝ E)) := by
  simpa using
    clarkeDifferential_eq_singleton_fderiv_of_contDiffAt f x hf.contDiffAt

/-- Under the local `C¹` hypothesis at `x`, membership in `∂ᶜ f(x)` is equivalent to being the
Fréchet derivative `fderiv ℝ f x`. -/
theorem mem_clarkeDifferential_iff_eq_fderiv_of_contDiffAt
    (f : E → ℝ) (x : E) (ξ : StrongDual ℝ E) (hf : ContDiffAt ℝ 1 f x) :
    ξ ∈ (∂ᶜ f) x ↔
      ξ = fderiv ℝ f x := by
  rw [clarkeDifferential_eq_singleton_fderiv_of_contDiffAt f x hf]
  simp

/-- For a globally `C¹` function, membership in `∂ᶜ f(x)` is equivalent to being the Fréchet
derivative `fderiv ℝ f x`. -/
theorem mem_clarkeDifferential_iff_eq_fderiv_of_contDiff
    (f : E → ℝ) (x : E) (ξ : StrongDual ℝ E) (hf : ContDiff ℝ 1 f) :
    ξ ∈ (∂ᶜ f) x ↔
      ξ = fderiv ℝ f x := by
  simpa using
    mem_clarkeDifferential_iff_eq_fderiv_of_contDiffAt f x ξ hf.contDiffAt
