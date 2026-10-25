/-
Copyright (c) 2025 Chenyi Li, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Chenyi Li, Zaiwen Wen
-/
import «experiment».«optlib-merge».tests.ConstrainedFoundationSmoke
import ReasLib.Analysis.Convex.Optimality
import ReasLib.Optimization.Duality.Lagrangian
import ReasLib.Analysis.Convex.Function
import Mathlib.Tactic
namespace OptlibRecovery.Constrained

section Duality

open Constrained_OptimizationProblem InnerProductSpace Set BigOperators

noncomputable section Definition

namespace Constrained_OptimizationProblem

variable {E : Type _} {τ σ : Finset ℕ}
variable {p : Constrained_OptimizationProblem E τ σ}

def dual_objective : (τ → ℝ) → (σ → ℝ) → EReal :=
  fun (lambda1 : τ → ℝ) (lambda2 : σ → ℝ) ↦
    ⨅ x ∈ p.domain, (p.Lagrange_function x lambda1 lambda2).toEReal

def dual_problem : Constrained_OptimizationProblem ((τ → ℝ) × (σ → ℝ)) ∅ σ where
  domain := {x | p.dual_objective x.1 x.2 ≠ ⊥}
  equality_constraints := fun _ _ ↦ 0
  inequality_constraints := fun i x ↦ if h : i ∈ σ then x.2 ⟨i, h⟩ else 0
  objective := fun x ↦ (p.dual_objective x.1 x.2).toReal
  eq_ine_not_intersect := by simp

def inf_value : EReal := sInf (Real.toEReal '' (p.objective '' (p.FeasSet)))

def sup_value : EReal := sSup (Real.toEReal '' (p.objective '' (p.FeasSet)))

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def KKT_point {E : Type*} {τ σ : Finset ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (self : Constrained_OptimizationProblem E τ σ)
    (x : E) (lambda : τ → ℝ) (mu : σ → ℝ) : Prop :=
  (gradient (fun m ↦ (self.Lagrange_function m lambda mu)) x = 0)
  ∧ (x ∈ self.FeasSet) ∧ (mu ≥ 0)
  ∧ (∀ i : σ, mu i * self.inequality_constraints i x = 0)

end Constrained_OptimizationProblem

end Definition

-- Reuse the already accepted arbitrary enumeration and two-family sign bridge.
theorem dual_objective_eq_canonical
    {E : Type*} {τ σ : Finset ℕ} (p : Constrained_OptimizationProblem E τ σ)
    (e : (τ ⊕ σ) ≃ Fin (Fintype.card (τ ⊕ σ)))
    (lambda1 : τ → ℝ) (lambda2 : σ → ℝ) :
    p.dual_objective lambda1 lambda2 =
      lagrangian_dual_objective p.domain p.objective
        (fun y => WithLp.toLp 2 (fun i =>
          -Sum.elim (fun j : τ => p.equality_constraints j y)
            (fun j : σ => p.inequality_constraints j y) (e.symm i)))
        (WithLp.toLp 2 (fun i => Sum.elim lambda1 lambda2 (e.symm i))) := by
  rw [Constrained_OptimizationProblem.dual_objective, lagrangian_dual_objective, sInf_image]
  apply iInf_congr
  intro y
  apply iInf_congr
  intro hy
  rw [lagrange_eq_canonical p e y lambda1 lambda2]

section WeakDuality

variable {E : Type _} {τ σ : Finset ℕ}
variable {p : Constrained_OptimizationProblem E τ σ} {x : E}

lemma empty_domain_inf_value_top {p : Constrained_OptimizationProblem E τ σ} (hp : (p.domain) = ∅) :
    p.inf_value = ⊤ := by
  unfold inf_value
  unfold FeasSet FeasPoint
  simp [hp]

lemma empty_FeasSet_inf_value_top {p : Constrained_OptimizationProblem E τ σ} (hp : (p.FeasSet) = ∅) :
    p.inf_value = ⊤ := by
  unfold inf_value; simp [hp]

lemma objective_le_sup {p : Constrained_OptimizationProblem E τ σ} (x : E) (hx : x ∈ p.FeasSet) :
    (p.objective x).toEReal ≤ p.sup_value := by
  unfold sup_value
  apply le_sSup
  simp; use x

lemma dual_objective_le_top_nonempty {p : Constrained_OptimizationProblem E τ σ} (hp : p.domain.Nonempty) :
    ∀ lambda1 lambda2, p.dual_objective lambda1 lambda2 < ⊤ := by
  intro lambda1 lambda2
  obtain ⟨y, hy⟩ := hp
  unfold dual_objective
  exact iInf_lt_top.mpr ⟨y, iInf_lt_top.mpr ⟨hy, EReal.coe_lt_top _⟩⟩

lemma dual_objective_eq_top_empty {p : Constrained_OptimizationProblem E τ σ} (hp : p.domain = ∅) :
    ∀ lambda1 lambda2, p.dual_objective lambda1 lambda2 = ⊤ := by
  intro lambda1 lambda2
  simp [dual_objective, hp]

lemma objective_infimum_global_minimum {p : Constrained_OptimizationProblem E τ σ}
    (hp : (p.objective x).toEReal = p.inf_value) (hx : x ∈ p.FeasSet) :
    p.Global_Minimum x := by
  refine ⟨hx, ?_⟩
  intro y hy
  apply EReal.coe_le_coe_iff.mp
  calc
    (p.objective x : EReal) = p.inf_value := hp
    _ ≤ (p.objective y : EReal) := sInf_le ⟨p.objective y, ⟨y, hy, rfl⟩, rfl⟩

lemma global_minimum_objective_infimum {p : Constrained_OptimizationProblem E τ σ}
    (hp : p.Global_Minimum x) :
    (p.objective x).toEReal = p.inf_value := by
  have hminE : IsMinOn (fun y ↦ (p.objective y : EReal)) p.FeasSet x :=
    hp.2.comp_mono EReal.coe_strictMono.monotone
  simpa only [inf_value, Set.image_image, Function.comp_def, sInf_image'] using
    (_root_.IsMinOn.iInf_eq (f := fun y ↦ (p.objective y : EReal))
      (s := p.FeasSet) (x₀ := x) hp.1 hminE).symm

lemma objective_maximum_global_maximum {p : Constrained_OptimizationProblem E τ σ}
    (hp : (p.objective x).toEReal = p.sup_value) (hx : x ∈ p.FeasSet) :
    p.Global_Maximum x := by
  refine ⟨hx, ?_⟩
  intro y hy
  apply EReal.coe_le_coe_iff.mp
  calc
    (p.objective y : EReal) ≤ p.sup_value := le_sSup ⟨p.objective y, ⟨y, hy, rfl⟩, rfl⟩
    _ = (p.objective x : EReal) := hp.symm

theorem weak_duality {p : Constrained_OptimizationProblem E τ σ}
    (lambda1 : τ → ℝ) {lambda2 : σ → ℝ} (mpos : lambda2 ≥ 0) :
    p.dual_objective lambda1 lambda2 ≤ p.inf_value := by
  classical
  let e := Fintype.equivFin (τ ⊕ σ)
  let g : E → EuclideanSpace ℝ (Fin (Fintype.card (τ ⊕ σ))) := fun y =>
    WithLp.toLp 2 (fun i => -Sum.elim (fun j : τ => p.equality_constraints j y)
      (fun j : σ => p.inequality_constraints j y) (e.symm i))
  let mu : EuclideanSpace ℝ (Fin (Fintype.card (τ ⊕ σ))) :=
    WithLp.toLp 2 (fun i => Sum.elim lambda1 lambda2 (e.symm i))
  have hpenalty : ∀ y ∈ p.FeasSet, dotProduct mu (g y) ≤ 0 := by
    intro y hy
    have he : ∑ i : τ, lambda1 i * p.equality_constraints i y = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hy.2.1 i i.2, mul_zero]
    have hi : 0 ≤ ∑ j : σ, lambda2 j * p.inequality_constraints j y := by
      apply Finset.sum_nonneg
      intro j hj
      exact mul_nonneg (mpos j) (hy.2.2 j j.2)
    have hL : p.Lagrange_function y lambda1 lambda2 ≤ p.objective y := by
      unfold Lagrange_function
      rw [he]
      linarith
    rw [lagrange_eq_canonical p e y lambda1 lambda2] at hL
    change p.objective y + dotProduct mu (g y) ≤ p.objective y at hL
    exact (add_le_iff_nonpos_right _).mp hL
  rw [dual_objective_eq_canonical p e lambda1 lambda2]
  have h := lagrangian_dual_objective_le_sInf_of_penalty_nonpos (f := p.objective) mu
    (show p.FeasSet ⊆ p.domain from fun _ hy => hy.1) hpenalty
  simpa only [Constrained_OptimizationProblem.inf_value, Set.image_image, Function.comp_def] using h

theorem weak_duality_aux {p : Constrained_OptimizationProblem E τ σ} (hp : (p.domain).Nonempty) :
    (p.dual_problem).sup_value ≤ p.inf_value := by
  unfold Constrained_OptimizationProblem.sup_value
  apply sSup_le
  rintro value ⟨obj, ⟨pair, hpair, rfl⟩, rfl⟩
  rcases pair with ⟨lambda1, lambda2⟩
  have hbot : p.dual_objective lambda1 lambda2 ≠ ⊥ := hpair.1
  have htop : p.dual_objective lambda1 lambda2 ≠ ⊤ :=
    ne_of_lt (dual_objective_le_top_nonempty hp lambda1 lambda2)
  change ((p.dual_objective lambda1 lambda2).toReal : EReal) ≤ p.inf_value
  rw [EReal.coe_toReal htop hbot]
  apply weak_duality lambda1
  intro j
  have hj := hpair.2.2 j j.2
  simpa [dual_problem, j.2] using hj

theorem weak_duality' {p : Constrained_OptimizationProblem E τ σ} :
    (p.dual_problem).sup_value ≤ p.inf_value := by
  by_cases hp : (p.domain).Nonempty
  · exact weak_duality_aux hp
  push Not at hp
  rw [empty_domain_inf_value_top hp]
  simp only [le_top]

end WeakDuality

section Convex

variable {E : Type _} {τ σ : Finset ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : Constrained_OptimizationProblem E τ σ}

lemma ConcaveOn.sum {α 𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜] [AddCommMonoid α][SMul 𝕜 α]
    {ι : Type*} [DecidableEq ι] {s : Finset ι} {t : s → α → 𝕜} {d : Set α}
    (h : ∀ i : s, ConcaveOn 𝕜 d (t i)) (hd : Convex 𝕜 d):
    ConcaveOn 𝕜 d (fun x => ∑ i : s, t i x) := by
  simpa using (_root_.ConcaveOn.finset_sum (𝕜 := 𝕜) Finset.univ
    (fun i : s => t i) hd (fun i _ => h i))

theorem convex_problem_convex_Lagrange {p : Constrained_OptimizationProblem E τ σ}
    (h : ConvexOn ℝ univ p.objective) (hτ : τ = ∅) (x : E)
    (hi : ∀ i ∈ σ, ConcaveOn ℝ univ (inequality_constraints p i))
    (lambda1 : τ → ℝ) (lambda2 : σ → ℝ)
    (hKKT : KKT_point p x lambda1 lambda2) :
    ConvexOn ℝ univ (fun m ↦ p.Lagrange_function m lambda1 lambda2) := by
  haveI : IsEmpty (↥τ) := by rw [hτ]; infer_instance
  unfold Lagrange_function
  apply ConvexOn.sub
  · apply ConvexOn.sub h
    simpa using (concaveOn_const (𝕜 := ℝ) (0 : ℝ) (s := (univ : Set E)) convex_univ)
  apply ConcaveOn.sum _ convex_univ
  intro i
  apply ConcaveOn.smul
  · unfold KKT_point at hKKT
    exact hKKT.2.2.1 i
  exact hi i i.2

omit [CompleteSpace E] in
theorem diff_problem_diff_Lagrange {p : Constrained_OptimizationProblem E τ σ}
    (hτ : τ = ∅) (x : E)
    (hf : DifferentiableAt ℝ p.objective x)
    (conti : ∀ i ∈ σ, DifferentiableAt ℝ (inequality_constraints p i) x)
    (lambda1 : τ → ℝ) (lambda2 : σ → ℝ) :
    DifferentiableAt ℝ (fun m ↦ p.Lagrange_function m lambda1 lambda2) x := by
  haveI : IsEmpty (↥τ) := by rw [hτ]; infer_instance
  apply DifferentiableAt.sub
  · apply DifferentiableAt.sub
    · exact hf
    simp
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.const_mul _ (lambda2 i)
  apply conti i i.2

theorem KKT_multipliers_objective_eq_Lagrangian {p : Constrained_OptimizationProblem E τ σ}
    (x : E) (lambda1 : τ → ℝ) (lambda2 : σ → ℝ)
    (hKKT : KKT_point p x lambda1 lambda2) :
    p.objective x = p.Lagrange_function x lambda1 lambda2 := by
  unfold KKT_point at hKKT
  have h1 : ∑ i : τ, lambda1 i * p.equality_constraints i x = 0 := by
    obtain hx := hKKT.2.1
    unfold FeasSet FeasPoint at hx
    simp at hx
    apply Finset.sum_eq_zero
    intro i _
    rw [hx.1.2 i i.2, mul_zero]
  have h2 : ∑ j : σ, lambda2 j * p.inequality_constraints j x = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hKKT.2.2.2]
  classical
  let e := Fintype.equivFin (τ ⊕ σ)
  rw [lagrange_eq_canonical p e x lambda1 lambda2, lagrangian_apply]
  have hidentity := lagrange_eq_canonical p e x lambda1 lambda2
  rw [lagrangian_apply] at hidentity
  simpa only [Lagrange_function, h1, h2, sub_zero] using hidentity

theorem KKT_multipliers_inf_value_aux {p : Constrained_OptimizationProblem E τ σ}
    (h : ConvexOn ℝ univ p.objective) (hτ : τ = ∅) (x : E)
    (hf : DifferentiableAt ℝ p.objective x)
    (hi : ∀ i ∈ σ, ConcaveOn ℝ univ (inequality_constraints p i))
    (conti : ∀ i ∈ σ, DifferentiableAt ℝ (inequality_constraints p i) x)
    (lambda1 : τ → ℝ) (lambda2 : σ → ℝ) (hg : p.Global_Minimum x)
    (hKKT : KKT_point p x lambda1 lambda2) :
    (⨅ x ∈ p.domain, (p.Lagrange_function x lambda1 lambda2).toEReal)
      = ((p.Lagrange_function x lambda1 lambda2).toEReal) := by
  have hd := diff_problem_diff_Lagrange hτ x hf conti lambda1 lambda2
  have hc := convex_problem_convex_Lagrange h hτ x hi lambda1 lambda2 hKKT
  have hgrad : HasGradientAt (fun y ↦ p.Lagrange_function y lambda1 lambda2) 0 x := by
    simpa only [hKKT.1] using hd.hasGradientAt
  have hfd : fderiv ℝ (fun y ↦ p.Lagrange_function y lambda1 lambda2) x = 0 := by
    simpa using hgrad.hasFDerivAt.fderiv
  have hmin := (hc.isMinOn_univ_iff_fderiv_eq_zero hd).mpr hfd
  classical
  let e := Fintype.equivFin (τ ⊕ σ)
  let g : E → EuclideanSpace ℝ (Fin (Fintype.card (τ ⊕ σ))) := fun y =>
    WithLp.toLp 2 (fun i => -Sum.elim (fun j : τ => p.equality_constraints j y)
      (fun j : σ => p.inequality_constraints j y) (e.symm i))
  let mu : EuclideanSpace ℝ (Fin (Fintype.card (τ ⊕ σ))) :=
    WithLp.toLp 2 (fun i => Sum.elim lambda1 lambda2 (e.symm i))
  have hminCanonical : IsMinOn (lagrangian p.objective g mu) p.domain x := by
    intro y hy
    change lagrangian p.objective g mu x ≤ lagrangian p.objective g mu y
    dsimp only [g, mu]
    rw [← lagrange_eq_canonical p e x lambda1 lambda2,
      ← lagrange_eq_canonical p e y lambda1 lambda2]
    exact hmin (Set.mem_univ y)
  have hcomp : dotProduct mu (g x) = 0 := by
    have hz := KKT_multipliers_objective_eq_Lagrangian x lambda1 lambda2 hKKT
    rw [lagrange_eq_canonical p e, lagrangian_apply] at hz
    change p.objective x = p.objective x + dotProduct mu (g x) at hz
    linarith
  have hvalue := lagrangian_dual_objective_eq_of_isMinOn_of_penalty_eq_zero
    hg.1.1 hminCanonical hcomp
  change p.dual_objective lambda1 lambda2 = (p.Lagrange_function x lambda1 lambda2 : EReal)
  calc
    p.dual_objective lambda1 lambda2 = (p.objective x : EReal) := by
      simpa only [dual_objective_eq_canonical p e lambda1 lambda2] using hvalue
    _ = (p.Lagrange_function x lambda1 lambda2 : EReal) :=
      congrArg (fun r : ℝ ↦ (r : EReal))
        (KKT_multipliers_objective_eq_Lagrangian x lambda1 lambda2 hKKT)

theorem KKT_multipliers_inf_value {p : Constrained_OptimizationProblem E τ σ}
    (h : ConvexOn ℝ univ p.objective) (hτ : τ = ∅) (x : E)
    (hf : DifferentiableAt ℝ p.objective x)
    (hi : ∀ i ∈ σ, ConcaveOn ℝ univ (inequality_constraints p i))
    (conti : ∀ i ∈ σ, DifferentiableAt ℝ (inequality_constraints p i) x)
    (lambda1 : τ → ℝ) (lambda2 : σ → ℝ) (hg : p.Global_Minimum x)
    (hKKT : KKT_point p x lambda1 lambda2) :
    (p.dual_problem).objective (lambda1, lambda2) = p.inf_value := by
  rw [← global_minimum_objective_infimum hg]
  simp; unfold dual_problem dual_objective; simp
  obtain hg1 := hg.1
  unfold FeasPoint at hg1
  unfold KKT_point at hKKT
  rw [KKT_multipliers_objective_eq_Lagrangian x lambda1 lambda2 hKKT]
  obtain hh := KKT_multipliers_inf_value_aux h hτ x hf hi conti lambda1 lambda2 hg hKKT
  exact congrArg EReal.toReal hh

theorem KKT_multipliers_dual_feasible {p : Constrained_OptimizationProblem E τ σ}
    (h : ConvexOn ℝ univ p.objective) (hτ : τ = ∅) (x : E)
    (hf : DifferentiableAt ℝ p.objective x)
    (hi : ∀ i ∈ σ, ConcaveOn ℝ univ (inequality_constraints p i))
    (conti : ∀ i ∈ σ, DifferentiableAt ℝ (inequality_constraints p i) x)
    (lambda1 : τ → ℝ) (lambda2 : σ → ℝ) (hg : p.Global_Minimum x)
    (hKKT : KKT_point p x lambda1 lambda2) :
    (lambda1, lambda2) ∈ (p.dual_problem).FeasSet := by
  unfold FeasSet FeasPoint
  unfold KKT_point at hKKT
  simp; constructor
  · unfold dual_problem; simp
    unfold dual_objective
    rw [KKT_multipliers_inf_value_aux h hτ x hf hi conti lambda1 lambda2 hg hKKT]; simp
  intro j hj
  unfold dual_problem; simp [hj]
  exact hKKT.2.2.1 ⟨j, hj⟩

theorem optimal_multipliers_solution_dual_problem {p : Constrained_OptimizationProblem E τ σ}
    (h : ConvexOn ℝ univ p.objective) (hτ : τ = ∅) (x : E)
    (hf : DifferentiableAt ℝ p.objective x)
    (hi : ∀ i ∈ σ, ConcaveOn ℝ univ (inequality_constraints p i))
    (conti : ∀ i ∈ σ, DifferentiableAt ℝ (inequality_constraints p i) x)
    (lambda1 : τ → ℝ) (lambda2 : σ → ℝ) (hg : p.Global_Minimum x)
    (hKKT : KKT_point p x lambda1 lambda2) :
    (p.dual_problem).Global_Maximum (lambda1, lambda2) := by
  apply objective_maximum_global_maximum
  · obtain h1 := KKT_multipliers_inf_value h hτ x hf hi conti lambda1 lambda2 hg hKKT
    obtain h2 := weak_duality' (p := p)
    have : (p.dual_problem).objective (lambda1, lambda2) ≤ (p.dual_problem).sup_value := by
      apply objective_le_sup _ (KKT_multipliers_dual_feasible h hτ x hf hi conti lambda1 lambda2 hg hKKT)
    rw [← h1] at h2
    symm; apply antisymm h2 this
  exact KKT_multipliers_dual_feasible h hτ x hf hi conti lambda1 lambda2 hg hKKT


end Convex

end Duality

end OptlibRecovery.Constrained
