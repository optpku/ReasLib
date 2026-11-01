import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_3
import FirstOrderMethodsOptimization_Beck_2017.Chap06.EuclideanL1Norm
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_8
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Proposition_6_2_3
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_10
import FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_10
import FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_5
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

open scoped RealInnerProductSpace
open scoped SoftThreshold

universe u v

section

variable {X : Type u} {Y : Type v}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/- Semantic search did not return a useful Chapter 15 AD-LPMM hit for this niche specialization,
so the owner/API choice was verified against the local Chapter 15 AD-LPMM files
(`Algorithm_15_5`, `Algorithm_15_8`, `Algorithm_15_9`) and the Chapter 6 soft-threshold
notation.

This item is `source-facing`: Algorithm 15.10 gives the concrete AD-LPMM specialization
`α = ρ L`, `β = ρ`, with `L = λ_max(Aᵀ A)`, together with explicit recursions for
`x^(k+1)`, `z^(k+1)`, and `y^(k+1)`. The public surface here therefore keeps:
- the exact Chapter 15 parameter choices `ad_lpmm_alpha_parameter` and
  `ad_lpmm_beta_parameter`;
- the explicit soft-thresholded `x`-update, guarded by the source-faithful condition `0 < L`;
- the recursive iterate families `ad_lpmm_x`, `ad_lpmm_z`, and `ad_lpmm_y` built from that
  guarded `x`-update;
- bridge theorems connecting those explicit recursions to the canonical linear-composite
  AD-LPMM owners from Algorithms 15.5, 15.8, and 15.9;
- reusable companion lemmas exposing the one-step `x`- and `z`-updates directly, and recovering
  those same formulas from any canonical `IsADLPMMTrajectory` carrying the Algorithm 15.10
  specialization data. -/

/- Positivity of the exact Algorithm 15.10 choice `α = ρ L`. -/
end

section

variable {Y : Type v}
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/- The Algorithm 15.10 choice `β = ρ` as the canonical Chapter 15 `z`-linearization
parameter for the linear-composite specialization `B = -I`. -/
end

section

variable {ι : Type u} {Y : Type v}
variable [Fintype ι]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

local notation "X" => EuclideanSpace ℝ ι

/- The Algorithm 15.10 `ℓ¹` regularizer `x ↦ λ ‖x‖₁`. -/
end

section

variable {ι : Type u} {Y : Type v}
variable [Fintype ι]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local notation "X" => EuclideanSpace ℝ ι

/- The explicit affine-average `z`-update used by Algorithm 15.10. -/
end

section

variable {ι : Type u} {κ : Type v}
variable [Fintype ι] [Fintype κ]

local notation "X" => EuclideanSpace ℝ ι
local notation "Y" => EuclideanSpace ℝ κ

/- The recursive internal Algorithm 15.10 state sequence. -/
private def source0_iterateState
    (A : X →ₗ[ℝ] Y) (ρ : PosReal) (lam : NNReal)
    (hL : 0 < adlpmm_linearization_bound (1 : PosReal) A)
    (b : Y) (x0 : X) (z0 y0 : Y) :
    ℕ → X × Y × Y
  | 0 => (x0, z0, y0)
  | k + 1 =>
      let ⟨xk, zk, yk⟩ := source0_iterateState A ρ lam hL b x0 z0 y0 k
      let xNext := ad_lpmm_x_update A ρ lam hL xk zk yk
      let zNext := ad_lpmm_z_update A b ρ xNext yk
      (xNext, zNext, admm_multiplier_update ρ A (-LinearMap.id) 0 yk xNext zNext)

/- The `x`-iterate sequence from Algorithm 15.10. -/
section

/- The Algorithm 15.10 `x`-sequence starts from `x^0 = x0`. -/
end

/- The explicit Algorithm 15.10 `x`-update belongs to the corresponding linear-composite
AD-LPMM `x`-step with `α = ρ L`. -/
namespace IsADLPMMTrajectory

/- For the Algorithm 15.10 specialization of the linear-composite AD-LPMM trajectory owner, the
canonical `x`-step is exactly the displayed soft-threshold update. -/
end IsADLPMMTrajectory

end
