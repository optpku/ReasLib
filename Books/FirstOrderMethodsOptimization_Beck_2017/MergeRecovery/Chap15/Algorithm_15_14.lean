import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_2
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_53
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_25
import FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_14
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap15.Algorithm_15_10
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

open scoped SoftThreshold

universe u v

section

variable {Y : Type u} {ι : Type v}
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/- Algorithm 15.14 is `source-facing`: it keeps only the basis-pursuit specialization of the
Algorithm 15.10 AD-LPMM recursion, namely the fixed branch `z^k = b` and the resulting
`x`- and `y`-iterates.

The chapter-level owner from `Algorithm_15_10` remains the canonical bridge for the generic
AD-LPMM recursion, including the explicit soft-thresholding step `ad_lpmm_x_update`.
This file keeps the source-facing basis-pursuit step-size names
`ad_lpmm_basis_pursuit_alpha_parameter` and `ad_lpmm_basis_pursuit_beta_parameter` only as thin
bridges to the canonical Chapter 15 owners from `Algorithm_15_10`, then specializes the recursive
iterate families to `λ = 1`, `z^k = b`, `x^0 = x0`, and `y^0 = y0`. The resulting public surface
keeps the source-facing basis-pursuit recursion and the singleton-constraint trajectory bridge
with `z = fun _ ↦ b` and `h₂ = δ_ ({b} : Set Y)`. -/

/- The basis-pursuit specialization of the explicit soft-thresholded AD-LPMM `x`-update is the
Algorithm 15.10 formula with `λ = 1` and `z^k = b`, under the standing positivity condition
`0 < adlpmm_linearization_bound (1 : PosReal) A`. -/
private def source0_basisPursuitState
    (ρ : PosReal) (A : E →ₗ[ℝ] Y)
    (hL : 0 < adlpmm_linearization_bound (1 : PosReal) A)
    (b : Y) (x0 : E) (y0 : Y) :
    ℕ → E × Y
  | 0 => (x0, y0)
  | k + 1 =>
      let statek := source0_basisPursuitState ρ A hL b x0 y0 k
      let xNext := ad_lpmm_basis_pursuit_x_update A ρ hL statek.1 b statek.2
      (xNext, admm_multiplier_update ρ A (-LinearMap.id) 0 statek.2 xNext b)

/- The basis-pursuit `x`-iterates from Algorithm 15.14, obtained by recursively applying the
soft-thresholded Chapter 15 `x`-update with `λ = 1` and `z^k = b`. -/
section

/- The basis-pursuit `x`-sequence starts from `x^0 = x0`. -/
end

end
