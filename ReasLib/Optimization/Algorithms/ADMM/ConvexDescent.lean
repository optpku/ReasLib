/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Sequences
public import ReasLib.Analysis.Calculus.LeastSquares
public import ReasLib.Analysis.Convex.Subdifferential.Within.Basic
public import ReasLib.Analysis.Convex.Subdifferential.Within.ClosedGraph
public import ReasLib.Analysis.Convex.Subdifferential.Within.InnerProduct
public import ReasLib.Analysis.Convex.Subdifferential.Within.Real
public import ReasLib.Analysis.Normed.Convex
public import ReasLib.Analysis.Series.SummationByParts
public import ReasLib.Lean.PrivateAccess
public import ReasLib.Optimization.Algorithms.ADMM.EnergyConvergence
public import ReasLib.Optimization.Algorithms.ADMM.PotentialDescent
public import ReasLib.Optimization.Algorithms.ADMM.Scheme
import all ReasLib.Optimization.Algorithms.ADMM.Internal.Context
import all ReasLib.Optimization.Algorithms.ADMM.Internal.Estimates
import all ReasLib.Optimization.Algorithms.ADMM.Internal.Energy
import all ReasLib.Optimization.Algorithms.ADMM.Internal.Summability

/-!
# Potential descent for convex Hilbert-space ADMM

For an ADMM orbit with convex objectives, positive penalty and relaxation
strictly between zero and the golden ratio, the potential centered at a KKT
triple decreases at each positive index. Its decrease bounds positive multiples
of the squared feasibility residual and squared second-block image step.

When a KKT triple exists, the squared residual norms and squared second-block
image steps are summable. These estimates hold for arbitrary continuous linear
constraint maps.
-/

noncomputable section

namespace ADMM
open Set InnerProductSpace Topology Filter InnerProduct Bornology Metric Real
open scoped Pointwise NNReal
section Hilbert
variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
section API
variable {f₁ : E₁ → ℝ} {f₂ : E₂ → ℝ} {A₁ : E₁ →L[ℝ] F} {A₂ : E₂ →L[ℝ] F}
variable {b : F} {ρ τ : ℝ} {x₁ : ℕ → E₁} {x₂ : ℕ → E₂} {y : ℕ → F}
variable (h : IsOrbit f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y)
variable (hf₁ : ConvexOn ℝ univ f₁) (hf₂ : ConvexOn ℝ univ f₂)
variable (hρ : 0 < ρ) (hτ : 0 < τ ∧ τ < (1+√5)/2)
include h hf₁ hf₂ hρ hτ

/-- Each positive-index step decreases the potential centered at any KKT triple.
The two positive coefficients control the second image step and feasibility. -/
public theorem IsOrbit.potential_descent (a₁ : E₁) (a₂ : E₂) (ell : F)
    (hk : IsKKT f₁ f₂ A₁ A₂ b a₁ a₂ (toDualMap ℝ F ell)) (n : ℕ+) :
    potential A₁ A₂ ρ τ a₁ a₂ ell (x₁ n) (x₂ n) (y n) -
      potential A₁ A₂ ρ τ a₁ a₂ ell (x₁ (n+1)) (x₂ (n+1)) (y (n+1)) ≥
      min τ (1+τ-τ^2)*ρ*‖A₂ (x₂ n-x₂ (n+1))‖^2 +
      min 1 (1+1/τ-τ)*ρ*‖A₁ (x₁ (n+1)-a₁)+A₂ (x₂ (n+1)-a₂)‖^2 := by
  let p := contextOfOrbit h hf₁ hf₂ hρ hτ
  let sol : KKTPoint p := ⟨a₁,a₂,ell,(kkt_iff p a₁ a₂ ell).mpr hk⟩

  exact Proof.Φ_isdescending (admm:=p) (admm_kkt:=sol) n

/-- For convex Hilbert-space ADMM, feasibility residuals have summable squares.
An existing KKT point is sufficient; no injectivity of the block maps is required. -/
public theorem IsOrbit.summable_residual_sq
    (hk : ∃ a₁ a₂ ell, IsKKT f₁ f₂ A₁ A₂ b a₁ a₂ (toDualMap ℝ F ell)) :
    Summable (fun n => ‖A₁ (x₁ n)+A₂ (x₂ n)-b‖^2) := by
  obtain ⟨a₁,a₂,ell,hk⟩ := hk
  let p := contextOfOrbit h hf₁ hf₂ hρ hτ
  let sol : KKTPoint p := ⟨a₁,a₂,ell,(kkt_iff p a₁ a₂ ell).mpr hk⟩

  have hs := Proof.Summable₁ (admm:=p) (admm_kkt:=sol)
  have he := (kkt_iff p a₁ a₂ ell).mp sol.h |>.2.2
  convert hs using 1
  funext n
  congr 2
  dsimp only [Proof.e₁,Proof.e₂,p,contextOfOrbit,sol]
  rw [map_sub,map_sub]
  change A₁ (x₁ n)+A₂ (x₂ n)-b = A₁ (x₁ n)-A₁ a₁+(A₂ (x₂ n)-A₂ a₂)
  change A₁ a₁+A₂ a₂=b at he
  rw [←he]
  abel

/-- The second block's image increments have summable squares, even without injectivity. -/
public theorem IsOrbit.summable_second_image_step_sq
    (hk : ∃ a₁ a₂ ell, IsKKT f₁ f₂ A₁ A₂ b a₁ a₂ (toDualMap ℝ F ell)) :
    Summable (fun n => ‖A₂ (x₂ (n+1)-x₂ n)‖^2) := by
  obtain ⟨a₁,a₂,ell,hk⟩ := hk
  let p := contextOfOrbit h hf₁ hf₂ hρ hτ
  let sol : KKTPoint p := ⟨a₁,a₂,ell,(kkt_iff p a₁ a₂ ell).mpr hk⟩

  exact Proof.Summable₂ (admm:=p) (admm_kkt:=sol)

end API
end Hilbert
end ADMM
