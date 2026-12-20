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
import all ReasLib.Optimization.Algorithms.ADMM.Internal.FiniteDimensional

/-!
# Convergence of finite-dimensional convex ADMM

For real-valued convex objectives on finite-dimensional real inner
product spaces, a positive penalty, and a multiplier step size strictly
between zero and the golden ratio, an ADMM orbit converges to a single
Karush–Kuhn–Tucker triple if a KKT triple exists and both constraint maps
are injective. The convergence is joint in the two primal variables
and the multiplier.
-/

noncomputable section

namespace ADMM
open Set InnerProductSpace Topology Filter InnerProduct Bornology Metric Real
open scoped Pointwise NNReal
section FiniteTerminal
variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {f₁ : E₁ → ℝ} {f₂ : E₂ → ℝ} {A₁ : E₁ →L[ℝ] F} {A₂ : E₂ →L[ℝ] F}
variable {b : F} {ρ τ : ℝ} {x₁ : ℕ → E₁} {x₂ : ℕ → E₂} {y : ℕ → F}
variable (h : IsOrbit f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y)
variable (hf₁ : ConvexOn ℝ univ f₁) (hf₂ : ConvexOn ℝ univ f₂)
variable (hρ : 0 < ρ) (hτ : 0 < τ ∧ τ < (1+√5)/2)
include h hf₁ hf₂ hρ hτ
/-- Full ADMM convergence to one KKT triple for the classical relaxed parameter
range. The limiting triple is obtained from the orbit; an arbitrary given KKT
point is used only to control the potential. -/
public theorem IsOrbit.exists_kkt_tendsto
    (hk : ∃ a₁ a₂ ell, IsKKT f₁ f₂ A₁ A₂ b a₁ a₂ (toDualMap ℝ F ell))
    (hA₁ : Function.Injective A₁) (hA₂ : Function.Injective A₂) :
    ∃ a₁ a₂ ell, IsKKT f₁ f₂ A₁ A₂ b a₁ a₂ (toDualMap ℝ F ell) ∧
      Tendsto (fun n => (x₁ n,x₂ n,y n)) atTop (𝓝 (a₁,a₂,ell)) := by
  obtain ⟨a₁,a₂,ell,hk⟩ := hk
  let p := contextOfOrbit h hf₁ hf₂ hρ hτ
  let sol : KKTPoint p := ⟨a₁,a₂,ell,(kkt_iff p a₁ a₂ ell).mpr hk⟩

  obtain ⟨u,v,z,hK,hu,hv,hz⟩ := Proof.ADMM_convergence (admm:=p) (admm_kkt:=sol) hA₁ hA₂
  exact ⟨u,v,z,(kkt_iff p u v z).mp hK,hu.prodMk_nhds (hv.prodMk_nhds hz)⟩
end FiniteTerminal
end ADMM
