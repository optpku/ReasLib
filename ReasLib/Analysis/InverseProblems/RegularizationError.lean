/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic
public import ReasLib.Analysis.InverseProblems.EstimationError

/-!
# Bias and noise in linear reconstruction

For a bounded forward operator `K` and a bounded reconstruction operator
`R`, the estimation error is the reconstruction of the noisy data minus
the true input. It splits into the truncation error `(R ∘ K - I) fTrue`
from noiseless data and the noise error obtained by applying `R` to the
additive perturbation.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 1 and 7.
-/

public section

namespace FilterRegularization

universe u v

variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The truncation error is the reconstruction bias `((R ∘L K) - 1) fTrue`. -/
@[expose]
def truncationError (R : F →L[ℝ] E) (K : E →L[ℝ] F) (fTrue : E) : E :=
  (((R ∘L K) - (1 : E →L[ℝ] E)) fTrue)

/-- The truncation error at `fTrue` equals the reconstruction bias
`((R ∘L K) - 1) fTrue`. -/
theorem truncationError_eq (R : F →L[ℝ] E) (K : E →L[ℝ] F) (fTrue : E) :
    truncationError R K fTrue = (((R ∘L K) - (1 : E →L[ℝ] E)) fTrue) := by
  unfold truncationError
  rfl

/-- The noise error is the propagated perturbation `R η`. -/
@[expose]
def noiseError (R : F →L[ℝ] E) (η : F) : E :=
  R η

/-- The noise error from the perturbation `η` equals its propagation `R η`. -/
theorem noiseError_eq (R : F →L[ℝ] E) (η : F) :
    noiseError R η = R η := by
  unfold noiseError
  rfl

/-- For noisy data `d = K fTrue + η`, the reconstruction error `R d - fTrue`
is the sum of the truncation error (reconstruction bias) and the propagated noise. -/
theorem reconstructionError_eq_truncation_add_noise
    {K : E →L[ℝ] F} {R : F →L[ℝ] E} {fTrue : E} {d η : F}
    (h_data : d = K fTrue + η) :
    R d - fTrue = truncationError R K fTrue + noiseError R η := by
  simp only [h_data, map_add, truncationError_eq, noiseError_eq, sub_apply,
    ContinuousLinearMap.comp_apply, one_apply_eq_self]
  simp only [sub_eq_add_neg]
  ac_rfl

end FilterRegularization
