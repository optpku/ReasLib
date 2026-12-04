/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic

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

section EstimationError

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The estimation error is the reconstruction error produced by applying `R` to noisy data
`K fTrue + noise`. -/
@[expose]
def estimationError (R : F →L[ℝ] H) (K : H →L[ℝ] F) (fTrue : H) (noise : F) : H :=
  R (K fTrue + noise) - fTrue

/-- The estimation error equals the reconstruction of `K fTrue + noise` minus `fTrue`. -/
theorem estimationError_def (R : F →L[ℝ] H) (K : H →L[ℝ] F) (fTrue : H) (noise : F) :
    estimationError R K fTrue noise = R (K fTrue + noise) - fTrue := by
  rfl

end EstimationError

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
