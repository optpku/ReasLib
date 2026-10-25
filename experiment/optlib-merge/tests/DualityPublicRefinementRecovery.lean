import ReasLib.Optimization.Duality.Lagrangian
import ReasLib.Analysis.Convex.Optimality
import «experiment».«optlib-merge».tests.WeakDualityRecovery
import Mathlib.Tactic
noncomputable section
open Set Matrix InnerProductSpace
namespace OptlibRecovery.DualityPublic
open Constrained Constrained.Constrained_OptimizationProblem
variable {E : Type*} {τ σ : Finset ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem optimal_multipliers_solution_dual_problem {p : Constrained_OptimizationProblem E τ σ}
    (h : ConvexOn ℝ univ p.objective) (hτ : τ = ∅) (x : E)
    (hf : DifferentiableAt ℝ p.objective x)
    (hi : ∀ i ∈ σ, ConcaveOn ℝ univ (p.inequality_constraints i))
    (conti : ∀ i ∈ σ, DifferentiableAt ℝ (p.inequality_constraints i) x)
    (lambda1 : τ → ℝ) (lambda2 : σ → ℝ) (hg : p.Global_Minimum x)
    (hKKT : KKT_point p x lambda1 lambda2) :
    p.dual_problem.Global_Maximum (lambda1,lambda2) := by
  classical
  let e := Fintype.equivFin (τ ⊕ σ)
  let g : E → EuclideanSpace ℝ (Fin (Fintype.card (τ ⊕ σ))) := fun y =>
    WithLp.toLp 2 (fun i => -Sum.elim (fun j : τ => p.equality_constraints j y)
      (fun j : σ => p.inequality_constraints j y) (e.symm i))
  let pack : (τ → ℝ) → (σ → ℝ) → EuclideanSpace ℝ (Fin (Fintype.card (τ ⊕ σ))) :=
    fun a b => WithLp.toLp 2 (fun i => Sum.elim a b (e.symm i))
  have hL (a : τ → ℝ) (b : σ → ℝ) (y : E) :
      p.Lagrange_function y a b = lagrangian p.objective g (pack a b) y :=
    lagrange_eq_canonical p e y a b
  have hq (a : τ → ℝ) (b : σ → ℝ) : p.dual_objective a b =
      lagrangian_dual_objective p.domain p.objective g (pack a b) :=
    dual_objective_eq_canonical p e a b
  have hd := diff_problem_diff_Lagrange hτ x hf conti lambda1 lambda2
  have hc := convex_problem_convex_Lagrange h hτ x hi lambda1 lambda2 hKKT
  have hgrad : HasGradientAt (fun y => p.Lagrange_function y lambda1 lambda2) 0 x := by
    simpa only [hKKT.1] using hd.hasGradientAt
  have hfd : fderiv ℝ (fun y => p.Lagrange_function y lambda1 lambda2) x = 0 := by
    simpa using hgrad.hasFDerivAt.fderiv
  have hmin := (hc.isMinOn_univ_iff_fderiv_eq_zero hd).mpr hfd
  have hminC : IsMinOn (lagrangian p.objective g (pack lambda1 lambda2)) p.domain x := by
    intro y hy
    change lagrangian p.objective g (pack lambda1 lambda2) x ≤
      lagrangian p.objective g (pack lambda1 lambda2) y
    rw [←hL,←hL]
    exact hmin (mem_univ y)
  have hcomp : dotProduct (pack lambda1 lambda2) (g x) = 0 := by
    have hz := KKT_multipliers_objective_eq_Lagrangian x lambda1 lambda2 hKKT
    rw [hL,lagrangian_apply] at hz
    linarith
  let M : Set (EuclideanSpace ℝ (Fin (Fintype.card (τ ⊕ σ)))) :=
    {ν | ∃ a : τ → ℝ, ∃ b : σ → ℝ, (∀ j, 0 ≤ b j) ∧ ν = pack a b}
  have hpenalty : ∀ ν ∈ M, dotProduct ν (g x) ≤ 0 := by
    rintro ν ⟨a,b,hb,rfl⟩
    have he : ∑ i : τ, a i*p.equality_constraints i x = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hKKT.2.1.2.1 i i.property,mul_zero]
    have hn : 0 ≤ ∑ j : σ, b j*p.inequality_constraints j x :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hb j) (hKKT.2.1.2.2 j j.property))
    have ht : lagrangian p.objective g (pack a b) x ≤ p.objective x := by
      rw [←hL]
      change p.objective x - (∑ i : τ, a i*p.equality_constraints i x) -
        (∑ j : σ, b j*p.inequality_constraints j x) ≤ p.objective x
      rw [he]
      linarith
    rw [lagrangian_apply] at ht
    linarith
  have hvalue := lagrangian_dual_objective_eq_of_isMinOn_of_penalty_eq_zero
    hKKT.2.1.1 hminC hcomp
  have hmax := isMaxOn_lagrangian_dual_objective_of_isMinOn
    (M:=M) hKKT.2.1.1 hminC hcomp hpenalty
  constructor
  · change p.dual_objective lambda1 lambda2 ≠ ⊥ ∧
      (∀ i ∈ (∅ : Finset ℕ), p.dual_problem.equality_constraints i (lambda1,lambda2) = 0) ∧
        ∀ j ∈ σ, 0 ≤ p.dual_problem.inequality_constraints j (lambda1,lambda2)
    refine ⟨?_,by simp,?_⟩
    · rw [hq,hvalue]
      exact EReal.coe_ne_bot _
    · intro j hj
      simpa only [dual_problem,dif_pos hj] using hKKT.2.2.1 ⟨j,hj⟩
  · intro ν hν
    change (p.dual_objective ν.1 ν.2).toReal ≤ (p.dual_objective lambda1 lambda2).toReal
    have hb : ∀ j : σ, 0 ≤ ν.2 j := by
      intro j
      simpa only [dual_problem,dif_pos j.property] using hν.2.2 j j.property
    apply EReal.coe_le_coe_iff.mp
    calc
      ((p.dual_objective ν.1 ν.2).toReal : EReal) ≤ p.dual_objective ν.1 ν.2 :=
        EReal.coe_toReal_le hν.1
      _ = lagrangian_dual_objective p.domain p.objective g (pack ν.1 ν.2) := hq _ _
      _ ≤ lagrangian_dual_objective p.domain p.objective g (pack lambda1 lambda2) :=
        hmax ⟨ν.1,ν.2,hb,rfl⟩
      _ = ((p.dual_objective lambda1 lambda2).toReal : EReal) := by
        rw [hvalue,hq,hvalue,EReal.toReal_coe]
end OptlibRecovery.DualityPublic
