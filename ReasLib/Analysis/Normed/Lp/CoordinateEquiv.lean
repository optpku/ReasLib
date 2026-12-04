module

public import Mathlib.Analysis.Normed.Lp.LpEquiv

@[expose] public section

namespace lp

/-- The coordinate-preserving continuous linear equivalence from real `N`-tuples to
`lp` at exponent two. -/
noncomputable def finRealContinuousLinearEquiv (N : ℕ) :
    (Fin N → ℝ) ≃L[ℝ] lp (fun _ : Fin N ↦ ℝ) 2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.trans
    (lpPiLpₗᵢ (fun _ : Fin N ↦ ℝ) ℝ).symm.toContinuousLinearEquiv

/-- The finite real coordinate equivalence acts by the canonical unbundled map through `PiLp`. -/
theorem finRealContinuousLinearEquiv_apply (N : ℕ) (x : Fin N → ℝ) :
    finRealContinuousLinearEquiv N x = Equiv.lpPiLp.symm (WithLp.toLp 2 x) := by
  ext i
  rfl

end lp
