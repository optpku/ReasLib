/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Mapping derivatives of curves by bounded linear operators -/

public section

variable {𝕜 𝕝 X Z : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕝]
  [NormedAlgebra 𝕜 𝕝] [NormedAddCommGroup X] [NormedAddCommGroup Z]
  [NormedSpace 𝕜 X] [NormedSpace 𝕜 Z] [NormedSpace 𝕝 X] [NormedSpace 𝕝 Z]
  [IsScalarTower 𝕜 𝕝 X] [IsScalarTower 𝕜 𝕝 Z]
  {f : 𝕜 → X} {f' : X} {t : 𝕜}

/-- Postcompose a curve by an operator which may be linear over a larger
field. In particular, this covers complex operators on real-time curves. -/
theorem HasDerivAt.map_clm (h : HasDerivAt f f' t) (L : X →L[𝕝] Z) :
    HasDerivAt (fun s => L (f s)) (L f') t :=
  (L.restrictScalars 𝕜).hasFDerivAt.comp_hasDerivAt t h

/-- Mapping a curve preserves one-sided derivatives as well. -/
theorem HasDerivWithinAt.map_clm {s : Set 𝕜} (h : HasDerivWithinAt f f' s t)
    (L : X →L[𝕝] Z) : HasDerivWithinAt (fun u => L (f u)) (L f') s t :=
  (L.restrictScalars 𝕜).hasFDerivAt.comp_hasDerivWithinAt t h

/-- Derivative of a curve of linear maps on a moving vector in its kernel. -/
theorem HasDerivAt.clm_apply_eq_zero_of_eventually
    {A : 𝕜 → X →L[𝕜] Z} {A' : X →L[𝕜] Z}
    (hA : HasDerivAt A A' t) (hf : HasDerivAt f f' t)
    (h : ∀ᶠ s in nhds t, A s (f s) = 0) : A' (f t) + A t f' = 0 :=
  (hA.clm_apply hf).unique ((hasDerivAt_const t (0 : Z)).congr_of_eventuallyEq h)

theorem HasDerivAt.clm_apply_eq_iff
    {A : 𝕜 → X →L[𝕜] Z} {A' : X →L[𝕜] Z}
    (hA : HasDerivAt A A' t) (hf : HasDerivAt f f' t)
    (h : ∀ᶠ s in nhds t, A s (f s) = 0) {z : Z} :
    A' (f t) = z ↔ A t f' = -z := by
  rw [eq_neg_of_add_eq_zero_right (hA.clm_apply_eq_zero_of_eventually hf h), neg_inj]
