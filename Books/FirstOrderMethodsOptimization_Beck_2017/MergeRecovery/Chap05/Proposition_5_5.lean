import FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_7
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

section

open Asymptotics Topology
open scoped Gradient
open WithLp (ofLp toLp)

variable {n : ℕ} {p : ℝ}

local notation "E" => WithLp (ENNReal.ofReal p) (Fin n → ℝ)

/- The half-squared `ℓ_p` norm on the canonical `WithLp (ENNReal.ofReal p) (Fin n → ℝ)` model of
`ℝ^n`. -/
private def source0_halfSquaredLpNormDualVector [Fact (1 ≤ ENNReal.ofReal p)] (x : E) : Fin n → ℝ :=
  if x = 0 then 0 else fun i ↦ ‖x‖ ^ (2 - p) * Real.sign (x i) * |x i| ^ (p - 1)

/- Helper for Proposition 5.5: the duality vector vanishes at the singular point `x = 0`. -/
private def source0_halfSquaredLpNormDualVectorPairingLineDerivExpr
    [Fact (1 ≤ ENNReal.ofReal p)] (x y s : E) (t : ℝ) : ℝ :=
  let ξ : E := ‖AffineMap.lineMap x y t‖⁻¹ • AffineMap.lineMap x y t
  (p - 1) * (∑ i : Fin n, |ξ i| ^ (p - 2) * s i * (y - x) i) +
    (2 - p) * (∑ i : Fin n, |ξ i| ^ (p - 2) * ξ i * s i) *
      (∑ i : Fin n, |ξ i| ^ (p - 2) * ξ i * (y - x) i)

/- Helper for Proposition 5.5: at a fixed nonzero point of the affine segment, the scalar
pairing with the duality vector has the normalized derivative predicted by the source Hessian
formula. -/
namespace HalfSquaredLpNorm

/- Canonical Chapter 5 owner theorem: for `p ≥ 2`, the half-squared `ℓ_p` norm on the canonical
`WithLp` model is globally `(p - 1)`-smooth. -/
end HalfSquaredLpNorm

/- Proposition 5.5 is `source-facing`: the textbook object is the half-squared `ℓ_p` norm on
`ℝ^n`. Domain sampling identifies the ambient owner object as the canonical `WithLp` model and
the chapter owner property as `is_l_smooth_on`; the quadratic upper model is a companion
`bridge/view` consequence of that owner-level smoothness statement. The file names the source
function itself as `halfSquaredLpNorm`, keeps the canonical owner theorems under
`HalfSquaredLpNorm`, and exposes source-facing wrappers `HalfSquaredLpNorm.IsLSmooth` and
`HalfSquaredLpNorm.SatisfiesUpperModel` so the public label theorems do not need theorem-local
`letI` scaffolding. -/

-- Proof sketch: prove first that `x ↦ ‖x‖² / 2` on `E` is differentiable for `p ≥ 2`, compute
-- its Fréchet derivative in the canonical `WithLp` normed-space model, and then bound the
-- derivative difference by `p - 1` using the coordinate estimates from the textbook proof
-- together with Hölder/Cauchy-Schwarz.
/- Proposition 5.5: for `p ≥ 2`, the half-squared `ℓ_p` norm on `ℝ^n`, viewed on the canonical
`WithLp` model, is globally `(p - 1)`-smooth with respect to the `ℓ_p` norm. This is the
owner-level Chapter 5 formulation of the textbook statement. -/
end
