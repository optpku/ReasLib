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

/-!
# Internal context for convex ADMM convergence

The private orbit structure packages two real-valued convex objectives,
a linear equality constraint on the two blocks, and the ADMM iterates in
real Hilbert spaces. It includes a positive penalty and a relaxation
parameter between zero and the golden ratio.

The module extracts the two augmented-Lagrangian minimization steps and
the multiplier recurrence. It also identifies the Hilbert-space KKT
conditions, written using adjoints and inner-product subgradients, with
the dual-space formulation of `ADMM.IsKKT`.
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
private structure ConvexOrbit (E₁ E₂ F : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] where
  f₁ : E₁ → ℝ
  f₂ : E₂ → ℝ
  A₁ : E₁ →L[ℝ] F
  A₂ : E₂ →L[ℝ] F
  b : F
  cf₁ : ConvexOn ℝ univ f₁
  cf₂ : ConvexOn ℝ univ f₂
  x₁ : ℕ → E₁
  x₂ : ℕ → E₂
  y : ℕ → F
  ρ : ℝ
  τ : ℝ
  hrho : 0 < ρ
  htau : 0 < τ ∧ τ < (1+√5)/2
  orbit : IsOrbit f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y
private def Augmented_Lagrangian_Function (E₁ E₂ F : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (opt : ConvexOrbit E₁ E₂ F) (ρ : ℝ) : E₁ × E₂ × F → ℝ :=
  fun (x₁,x₂,y) => augmentedLagrangian
    (fun p : E₁ × E₂ => opt.f₁ p.1+opt.f₂ p.2)
    (fun p : E₁ × E₂ => opt.A₁ p.1+opt.A₂ p.2-opt.b)
    (toDualMap ℝ F y) ρ (x₁,x₂)

private theorem ConvexOrbit.lscf₁ [FiniteDimensional ℝ E₁] (p : ConvexOrbit E₁ E₂ F) : LowerSemicontinuous p.f₁ :=
  (continuousOn_univ.mp (p.cf₁.continuousOn isOpen_univ)).lowerSemicontinuous
private theorem ConvexOrbit.lscf₂ [FiniteDimensional ℝ E₂] (p : ConvexOrbit E₁ E₂ F) : LowerSemicontinuous p.f₂ :=
  (continuousOn_univ.mp (p.cf₂.continuousOn isOpen_univ)).lowerSemicontinuous
private theorem ConvexOrbit.itex₁ (p : ConvexOrbit E₁ E₂ F) : ∀ k, IsMinOn (fun u => Augmented_Lagrangian_Function E₁ E₂ F p p.ρ (u,p.x₂ k,p.y k)) univ (p.x₁ (k+1)) := by
    intro k u hu
    have hh := p.orbit.1 k hu
    change augmentedLagrangian p.f₁ (fun v => p.A₁ v+p.A₂ (p.x₂ k)-p.b) (toDualMap ℝ F (p.y k)) p.ρ (p.x₁ (k+1)) ≤
      augmentedLagrangian p.f₁ (fun v => p.A₁ v+p.A₂ (p.x₂ k)-p.b) (toDualMap ℝ F (p.y k)) p.ρ u at hh
    change augmentedLagrangian (fun q : E₁ × E₂ => p.f₁ q.1+p.f₂ q.2)
      (fun q : E₁ × E₂ => p.A₁ q.1+p.A₂ q.2-p.b) (toDualMap ℝ F (p.y k)) p.ρ (p.x₁ (k+1),p.x₂ k) ≤
      augmentedLagrangian (fun q : E₁ × E₂ => p.f₁ q.1+p.f₂ q.2)
      (fun q : E₁ × E₂ => p.A₁ q.1+p.A₂ q.2-p.b) (toDualMap ℝ F (p.y k)) p.ρ (u,p.x₂ k)
    dsimp only [Augmented_Lagrangian_Function,augmentedLagrangian] at hh ⊢
    linarith
private theorem ConvexOrbit.itex₂ (p : ConvexOrbit E₁ E₂ F) : ∀ k, IsMinOn (fun u => Augmented_Lagrangian_Function E₁ E₂ F p p.ρ (p.x₁ (k+1),u,p.y k)) univ (p.x₂ (k+1)) := by
    intro k u hu
    have hh := p.orbit.2.1 k hu
    change augmentedLagrangian p.f₂ (fun v => p.A₁ (p.x₁ (k+1))+p.A₂ v-p.b) (toDualMap ℝ F (p.y k)) p.ρ (p.x₂ (k+1)) ≤
      augmentedLagrangian p.f₂ (fun v => p.A₁ (p.x₁ (k+1))+p.A₂ v-p.b) (toDualMap ℝ F (p.y k)) p.ρ u at hh
    change augmentedLagrangian (fun q : E₁ × E₂ => p.f₁ q.1+p.f₂ q.2)
      (fun q : E₁ × E₂ => p.A₁ q.1+p.A₂ q.2-p.b) (toDualMap ℝ F (p.y k)) p.ρ (p.x₁ (k+1),p.x₂ (k+1)) ≤
      augmentedLagrangian (fun q : E₁ × E₂ => p.f₁ q.1+p.f₂ q.2)
      (fun q : E₁ × E₂ => p.A₁ q.1+p.A₂ q.2-p.b) (toDualMap ℝ F (p.y k)) p.ρ (p.x₁ (k+1),u)
    dsimp only [Augmented_Lagrangian_Function,augmentedLagrangian] at hh ⊢
    linarith
private theorem ConvexOrbit.itey (p : ConvexOrbit E₁ E₂ F) : ∀ k, p.y (k+1)=p.y k+(p.τ*p.ρ) • (p.A₁ (p.x₁ (k+1))+p.A₂ (p.x₂ (k+1))-p.b) := p.orbit.2.2
private abbrev SubderivAt := @innerProductSubdifferentialAt
private theorem SubderivAt_eq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : X → ℝ) (x : X) : SubderivAt f x = innerProductSubdifferentialAt f x := rfl
private structure Convex_KKT (x₁ : E₁) (x₂ : E₂) (y : F) (opt : ConvexOrbit E₁ E₂ F) : Prop where
  subgrad₁ : -(ContinuousLinearMap.adjoint opt.A₁) y ∈ SubderivAt opt.f₁ x₁
  subgrad₂ : -(ContinuousLinearMap.adjoint opt.A₂) y ∈ SubderivAt opt.f₂ x₂
  eq : opt.A₁ x₁ + opt.A₂ x₂ = opt.b
private theorem sourceLagrangian_eq (E₁ E₂ F : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (opt : ConvexOrbit E₁ E₂ F) (ρ : ℝ) (x₁ : E₁) (x₂ : E₂) (y : F) :
    Augmented_Lagrangian_Function E₁ E₂ F opt ρ (x₁,x₂,y)=
      opt.f₁ x₁+opt.f₂ x₂+inner ℝ y (opt.A₁ x₁+opt.A₂ x₂-opt.b)+ρ/2*‖opt.A₁ x₁+opt.A₂ x₂-opt.b‖^2 := by
  simp only [Augmented_Lagrangian_Function, augmentedLagrangian, toDualMap_apply_apply]
private theorem subgradientAt_mono {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {f : X → ℝ} {x y u v : X} (hu : u ∈ SubderivAt f x) (hv : v ∈ SubderivAt f y) :
    inner ℝ (u-v) (x-y) ≥ (0:ℝ) := by
  rw [SubderivAt_eq,mem_innerProductSubdifferentialAt_iff] at hu hv
  have hp : toDualMap ℝ X u ∈ subdifferentialWithinAt f univ x := by simpa only [subdifferentialWithinAt_univ] using hu
  have hq : toDualMap ℝ X v ∈ subdifferentialWithinAt f univ y := by simpa only [subdifferentialWithinAt_univ] using hv
  simpa only [sub_apply,toDualMap_apply_apply,inner_sub_left] using
    subdifferentialWithinAt_monotone hp hq (mem_univ x) (mem_univ y)
private theorem inv_bounded₂ {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ X]
    (A : X →L[ℝ] Y) (h : Function.Injective A) : ∃ C > 0, ∀ x : X, ‖x‖ ≤ C*‖A x‖ := by
  obtain ⟨K,hK,hAnti⟩ := A.toLinearMap.injective_iff_antilipschitz.mp h
  exact ⟨(K:ℝ),by exact_mod_cast hK,fun x => A.bound_of_antilipschitz hAnti x⟩
private theorem norm_comm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (x y : X) :
    ‖A (x-y)‖=‖A (y-x)‖ := by rw [map_sub,map_sub,norm_sub_rev]
private theorem Image_subgradient_closed {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {f : X → ℝ} {x g : ℕ → X} {a p : X}
    (hm : ∀ n, g n ∈ SubderivAt f (x n)) (hf : LowerSemicontinuous f)
    (hx : Tendsto x atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 p)) : p ∈ SubderivAt f a := by
  have hp := hx.prodMk_nhds (((toDualMap ℝ X).continuous.tendsto p).comp hg)
  have he := (isClosed_graph_subdifferentialWithinAt f univ hf).mem_of_tendsto hp
    (Eventually.of_forall (fun n => show (x n,toDualMap ℝ X (g n)) ∈
      {z : X × StrongDual ℝ X | z.2 ∈ subdifferentialWithinAt f univ z.1} from by
        change toDualMap ℝ X (g n) ∈ subdifferentialWithinAt f univ (x n)
        rw [subdifferentialWithinAt_univ, ←mem_innerProductSubdifferentialAt_iff]
        exact hm n))
  rw [SubderivAt_eq,mem_innerProductSubdifferentialAt_iff,←subdifferentialWithinAt_univ]
  exact he
variable (admm : ConvexOrbit E₁ E₂ F)

private structure KKTPoint where
   x₁ : E₁
   x₂ : E₂
   y : F
   h : Convex_KKT x₁ x₂ y admm

variable (admm_kkt : KKTPoint admm)
private def contextOfOrbit
    {f₁ : E₁ → ℝ} {f₂ : E₂ → ℝ} {A₁ : E₁ →L[ℝ] F} {A₂ : E₂ →L[ℝ] F}
    {b : F} {ρ τ : ℝ} {x₁ : ℕ → E₁} {x₂ : ℕ → E₂} {y : ℕ → F}
    (h : IsOrbit f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y)
    (hf₁ : ConvexOn ℝ univ f₁) (hf₂ : ConvexOn ℝ univ f₂)
    (hρ : 0 < ρ) (hτ : 0 < τ ∧ τ < (1+√5)/2) : ConvexOrbit E₁ E₂ F where
  f₁ := f₁
  f₂ := f₂
  A₁ := A₁
  A₂ := A₂
  b := b
  cf₁ := hf₁
  cf₂ := hf₂
  x₁ := x₁
  x₂ := x₂
  y := y
  ρ := ρ
  τ := τ
  hrho := hρ
  htau := hτ
  orbit := h

private theorem adjoint_toDual (A : E₁ →L[ℝ] F) (y : F) :
    toDualMap ℝ E₁ (-(ContinuousLinearMap.adjoint A) y)= -((toDualMap ℝ F y).comp A) := by
  ext x
  simp only [toDualMap_apply_apply,neg_apply,ContinuousLinearMap.comp_apply,
    inner_neg_left,ContinuousLinearMap.adjoint_inner_left]

private theorem kkt_iff (p : ConvexOrbit E₁ E₂ F) (a₁ : E₁) (a₂ : E₂) (ell : F) :
    Convex_KKT a₁ a₂ ell p ↔ IsKKT p.f₁ p.f₂ p.A₁ p.A₂ p.b a₁ a₂ (toDualMap ℝ F ell) := by
  have h₁ : -(ContinuousLinearMap.adjoint p.A₁) ell ∈ SubderivAt p.f₁ a₁ ↔
      -((toDualMap ℝ F ell).comp p.A₁) ∈ subdifferentialAt p.f₁ a₁ := by
    rw [SubderivAt_eq,mem_innerProductSubdifferentialAt_iff,adjoint_toDual]
  have h₂ : -(ContinuousLinearMap.adjoint p.A₂) ell ∈ SubderivAt p.f₂ a₂ ↔
      -((toDualMap ℝ F ell).comp p.A₂) ∈ subdifferentialAt p.f₂ a₂ := by
    rw [SubderivAt_eq,mem_innerProductSubdifferentialAt_iff,adjoint_toDual]
  constructor
  · intro hp
    exact ⟨h₁.mp hp.subgrad₁,h₂.mp hp.subgrad₂,hp.eq⟩
  · rintro ⟨hg₁,hg₂,hfeas⟩
    exact ⟨h₁.mpr hg₁,h₂.mpr hg₂,hfeas⟩
end Hilbert
end ADMM
