import ReasLib.Optimization.Duality.AugmentedLagrangian
import ReasLib.Order.Minimizer
import experiment.«optlib-merge».tests.SubgradientViewDataRecovery
import Mathlib.Analysis.InnerProductSpace.Adjoint
noncomputable section
open Set InnerProductSpace
namespace OptlibRecovery.ADMMScheme
open OptlibRecovery.SubgradientView
variable (E₁ E₂ F : Type*)
[NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
[NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
[NormedAddCommGroup F ] [InnerProductSpace ℝ F ] [FiniteDimensional ℝ F]

-- The basic form of the problem solved by admm
class OptProblem [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] [FiniteDimensional ℝ F] where
   f₁ : E₁ → ℝ
   f₂ : E₂ → ℝ
   A₁ : E₁ →L[ℝ] F
   A₂ : E₂ →L[ℝ] F
   b  : F
   lscf₁ : LowerSemicontinuous f₁
   lscf₂ : LowerSemicontinuous f₂
   cf₁ : ConvexOn ℝ univ f₁
   cf₂ : ConvexOn ℝ univ f₂
   nonempty : ∃ x₁ x₂ ,(A₁ x₁) + (A₂ x₂) - b = 0 ∧ IsMinOn (fun (x₁,x₂) ↦ f₁ x₁ + f₂ x₂) univ (x₁,x₂)

-- The subproblem of admm has a unique solution
def Admm_sub_Isunique {E : Type*}(f : E → ℝ)(x : E)(_h : IsMinOn f univ x): Prop :=
   ∃ y , IsMinOn f univ y → x = y

-- Augmented Lagrangian Function
def Augmented_Lagrangian_Function (opt : OptProblem E₁ E₂ F) (ρ : ℝ) : E₁ × E₂ × F → ℝ :=
   fun (x₁,x₂,y) => augmentedLagrangian
     (fun p : E₁ × E₂ => opt.f₁ p.1+opt.f₂ p.2)
     (fun p : E₁ × E₂ => opt.A₁ p.1+opt.A₂ p.2-opt.b)
     (toDualMap ℝ F y) ρ (x₁,x₂)

-- The basic iteration format of ADMM
class ADMM extends (OptProblem E₁ E₂ F) where
   x₁ : ℕ → E₁
   x₂ : ℕ → E₂
   y  : ℕ → F
   ρ  : ℝ
   τ  : ℝ
   hrho : ρ > 0
   htau  : 0 < τ ∧ τ < ( 1 + √ 5 ) / 2
   itex₁ : ∀ k, IsMinOn (fun x₁ ↦ (Augmented_Lagrangian_Function E₁ E₂ F toOptProblem ρ) (x₁ , x₂ k , y k)) univ (x₁ ( k + 1 ))
   uitex₁ : ∀ k , Admm_sub_Isunique (fun x₁ ↦ (Augmented_Lagrangian_Function E₁ E₂ F toOptProblem ρ) (x₁ , x₂ k , y k)) (x₁ ( k + 1 )) (itex₁ k)
   itex₂ : ∀ k, IsMinOn (fun x₂ ↦ (Augmented_Lagrangian_Function E₁ E₂ F toOptProblem ρ) (x₁ (k+1) , x₂ , y k)) univ (x₂ ( k + 1 ))
   uitex₂ : ∀ k , Admm_sub_Isunique (fun x₂ ↦ (Augmented_Lagrangian_Function E₁ E₂ F toOptProblem ρ) (x₁ (k+1) , x₂ , y k)) (x₂ ( k + 1 )) (itex₂ k)
   itey : ∀ k, y (k + 1) = y k + (τ * ρ) • ((A₁ $ x₁ (k + 1)) + (A₂ $ x₂ (k + 1)) - b)

-- Convex KKT condition
variable {E₁ E₂ F} in
class Convex_KKT (x₁ : E₁ )(x₂ : E₂)(y : F) (opt : OptProblem E₁ E₂ F) :Prop where
   subgrad₁ : -(ContinuousLinearMap.adjoint opt.A₁) y ∈ SubderivAt opt.f₁ x₁
   subgrad₂ : -(ContinuousLinearMap.adjoint opt.A₂) y ∈ SubderivAt opt.f₂ x₂
   eq       :  (opt.A₁ x₁) + (opt.A₂ x₂) = opt.b


theorem sourceLagrangian_eq (opt : OptProblem E₁ E₂ F) (ρ : ℝ) (x₁ : E₁) (x₂ : E₂) (y : F) :
    Augmented_Lagrangian_Function E₁ E₂ F opt ρ (x₁,x₂,y)=
      opt.f₁ x₁+opt.f₂ x₂+inner ℝ y (opt.A₁ x₁+opt.A₂ x₂-opt.b)+ρ/2*‖opt.A₁ x₁+opt.A₂ x₂-opt.b‖^2 := by
  simp only [Augmented_Lagrangian_Function, augmentedLagrangian, toDualMap_apply_apply]

theorem sourceUnique_iff_true {E : Type*} (f : E → ℝ) (x : E) (hx : IsMinOn f univ x) :
    Admm_sub_Isunique f x hx ↔ True := ⟨fun _=>True.intro, fun _=>⟨x,fun _=>rfl⟩⟩

theorem strongExistence_iff (f₁ : E₁ → ℝ) (f₂ : E₂ → ℝ) (A₁ : E₁ →L[ℝ] F)
    (A₂ : E₂ →L[ℝ] F) (b : F) :
    (∃ x₁ x₂, A₁ x₁+A₂ x₂-b=0 ∧ IsMinOn (fun p : E₁ × E₂ => f₁ p.1+f₂ p.2) univ (x₁,x₂)) ↔
      ({p : E₁ × E₂ | A₁ p.1+A₂ p.2-b=0} ∩
        unconstrained_problem_solutions (fun p : E₁ × E₂ => f₁ p.1+f₂ p.2)).Nonempty := by
  constructor
  · rintro ⟨x₁,x₂,hfeas,hmin⟩
    exact ⟨(x₁,x₂),hfeas,hmin⟩
  · rintro ⟨⟨x₁,x₂⟩,hfeas,hmin⟩
    exact ⟨x₁,x₂,hfeas,hmin⟩

structure ProblemData where
  f₁ : E₁ → ℝ
  f₂ : E₂ → ℝ
  A₁ : E₁ →L[ℝ] F
  A₂ : E₂ →L[ℝ] F
  b : F
  lscf₁ : LowerSemicontinuous f₁
  lscf₂ : LowerSemicontinuous f₂
  cf₁ : ConvexOn ℝ univ f₁
  cf₂ : ConvexOn ℝ univ f₂
  nonempty : ({p : E₁ × E₂ | A₁ p.1+A₂ p.2-b=0} ∩
    unconstrained_problem_solutions (fun p : E₁ × E₂ => f₁ p.1+f₂ p.2)).Nonempty

def problemDataEquiv : OptProblem E₁ E₂ F ≃ ProblemData E₁ E₂ F where
  toFun p := {
    f₁:=p.f₁, f₂:=p.f₂, A₁:=p.A₁, A₂:=p.A₂, b:=p.b
    lscf₁:=p.lscf₁, lscf₂:=p.lscf₂, cf₁:=p.cf₁, cf₂:=p.cf₂
    nonempty:=(strongExistence_iff E₁ E₂ F p.f₁ p.f₂ p.A₁ p.A₂ p.b).mp p.nonempty }
  invFun p := {
    f₁:=p.f₁, f₂:=p.f₂, A₁:=p.A₁, A₂:=p.A₂, b:=p.b
    lscf₁:=p.lscf₁, lscf₂:=p.lscf₂, cf₁:=p.cf₁, cf₂:=p.cf₂
    nonempty:=(strongExistence_iff E₁ E₂ F p.f₁ p.f₂ p.A₁ p.A₂ p.b).mpr p.nonempty }
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

def lagrangianView (p : ProblemData E₁ E₂ F) (ρ : ℝ) : E₁ × E₂ × F → ℝ :=
  Augmented_Lagrangian_Function E₁ E₂ F ((problemDataEquiv E₁ E₂ F).symm p) ρ

structure OrbitData where
  problem : ProblemData E₁ E₂ F
  x₁ : ℕ → E₁
  x₂ : ℕ → E₂
  y : ℕ → F
  ρ : ℝ
  τ : ℝ
  hrho : 0 < ρ
  htau : 0 < τ ∧ τ < (1+Real.sqrt 5)/2
  itex₁ : ∀ k, IsMinOn (fun u => lagrangianView E₁ E₂ F problem ρ (u,x₂ k,y k)) univ (x₁ (k+1))
  itex₂ : ∀ k, IsMinOn (fun u => lagrangianView E₁ E₂ F problem ρ (x₁ (k+1),u,y k)) univ (x₂ (k+1))
  itey : ∀ k, y (k+1)=y k+(τ*ρ) • (problem.A₁ (x₁ (k+1))+problem.A₂ (x₂ (k+1))-problem.b)

def orbitDataEquiv : ADMM E₁ E₂ F ≃ OrbitData E₁ E₂ F where
  toFun p := {
    problem:=problemDataEquiv E₁ E₂ F p.toOptProblem
    x₁:=p.x₁, x₂:=p.x₂, y:=p.y, ρ:=p.ρ, τ:=p.τ
    hrho:=p.hrho, htau:=p.htau
    itex₁:=p.itex₁, itex₂:=p.itex₂, itey:=p.itey }
  invFun p := {
    toOptProblem:=(problemDataEquiv E₁ E₂ F).symm p.problem
    x₁:=p.x₁, x₂:=p.x₂, y:=p.y, ρ:=p.ρ, τ:=p.τ
    hrho:=p.hrho, htau:=p.htau
    itex₁:=p.itex₁, itex₂:=p.itex₂, itey:=p.itey
    uitex₁:=fun k=>⟨p.x₁ (k+1),fun _=>rfl⟩
    uitex₂:=fun k=>⟨p.x₂ (k+1),fun _=>rfl⟩ }
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

theorem problemDataEquiv_f₁ (p : OptProblem E₁ E₂ F) :
    (problemDataEquiv E₁ E₂ F p).f₁=p.f₁ := rfl

theorem problemDataEquiv_f₂ (p : OptProblem E₁ E₂ F) :
    (problemDataEquiv E₁ E₂ F p).f₂=p.f₂ := rfl

theorem problemDataEquiv_A₁ (p : OptProblem E₁ E₂ F) :
    (problemDataEquiv E₁ E₂ F p).A₁=p.A₁ := rfl

theorem problemDataEquiv_A₂ (p : OptProblem E₁ E₂ F) :
    (problemDataEquiv E₁ E₂ F p).A₂=p.A₂ := rfl

theorem problemDataEquiv_b (p : OptProblem E₁ E₂ F) :
    (problemDataEquiv E₁ E₂ F p).b=p.b := rfl

theorem orbitDataEquiv_x₁ (p : ADMM E₁ E₂ F) :
    (orbitDataEquiv E₁ E₂ F p).x₁=p.x₁ := rfl

theorem orbitDataEquiv_x₂ (p : ADMM E₁ E₂ F) :
    (orbitDataEquiv E₁ E₂ F p).x₂=p.x₂ := rfl

theorem orbitDataEquiv_y (p : ADMM E₁ E₂ F) :
    (orbitDataEquiv E₁ E₂ F p).y=p.y := rfl

theorem orbitDataEquiv_ρ (p : ADMM E₁ E₂ F) :
    (orbitDataEquiv E₁ E₂ F p).ρ=p.ρ := rfl

theorem orbitDataEquiv_τ (p : ADMM E₁ E₂ F) :
    (orbitDataEquiv E₁ E₂ F p).τ=p.τ := rfl

def dualKKTConditions (f₁ : E₁ → ℝ) (f₂ : E₂ → ℝ) (A₁ : E₁ →L[ℝ] F)
    (A₂ : E₂ →L[ℝ] F) (b : F) (x₁ : E₁) (x₂ : E₂) (ℓ : F →L[ℝ] ℝ) : Prop :=
  -(ℓ.comp A₁) ∈ subdifferentialAt f₁ x₁ ∧ -(ℓ.comp A₂) ∈ subdifferentialAt f₂ x₂ ∧ A₁ x₁+A₂ x₂=b

theorem adjoint_toDual (A : E₁ →L[ℝ] F) (y : F) :
    toDualMap ℝ E₁ (-(ContinuousLinearMap.adjoint A) y)= -((toDualMap ℝ F y).comp A) := by
  ext x
  simp only [toDualMap_apply_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
    inner_neg_left, ContinuousLinearMap.adjoint_inner_left]

theorem convexKKT_iff (opt : OptProblem E₁ E₂ F) (x₁ : E₁) (x₂ : E₂) (y : F) :
    Convex_KKT x₁ x₂ y opt ↔ dualKKTConditions E₁ E₂ F opt.f₁ opt.f₂ opt.A₁ opt.A₂ opt.b x₁ x₂ (toDualMap ℝ F y) := by
  have h₁ : -(ContinuousLinearMap.adjoint opt.A₁) y ∈ SubderivAt opt.f₁ x₁ ↔
      -((toDualMap ℝ F y).comp opt.A₁) ∈ subdifferentialAt opt.f₁ x₁ := by
    rw [SubderivAt_eq, mem_innerProductSubdifferentialAt_iff, adjoint_toDual]
  have h₂ : -(ContinuousLinearMap.adjoint opt.A₂) y ∈ SubderivAt opt.f₂ x₂ ↔
      -((toDualMap ℝ F y).comp opt.A₂) ∈ subdifferentialAt opt.f₂ x₂ := by
    rw [SubderivAt_eq, mem_innerProductSubdifferentialAt_iff, adjoint_toDual]
  constructor
  · intro hp
    exact ⟨h₁.mp hp.subgrad₁,h₂.mp hp.subgrad₂,hp.eq⟩
  · rintro ⟨hg₁,hg₂,hfeas⟩
    exact ⟨h₁.mpr hg₁,h₂.mpr hg₂,hfeas⟩
end OptlibRecovery.ADMMScheme
