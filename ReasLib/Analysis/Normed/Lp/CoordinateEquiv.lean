/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Lp.LpEquiv

/-!
# Finite real coordinates in ℓ²

The space of real `N`-tuples is continuously linearly equivalent to the
corresponding `lp` space at exponent two. The equivalence preserves each
coordinate and factors through the finite product space `PiLp`.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 9.
-/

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
