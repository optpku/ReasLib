/-
Copyright (c) 2024 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Shengyang Xu, Yuxuan Wu
-/
import «experiment».«optlib-merge».tests.ConstrainedFoundationRecovery
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
set_option linter.unusedVariables false
noncomputable section
namespace OptlibRecovery.Constrained
open Constrained_OptimizationProblem Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {τ σ : Finset ℕ} {p : Constrained_OptimizationProblem E τ σ}

-- No CompleteSpace is assumed: the source explicitly omits it.
theorem inactive_constraint_one (x v : E) (hx : x ∈ p.FeasSet)
    (conti : ∀ i ∈ σ, ContDiffAt ℝ (1 : ℕ) (inequality_constraints p i) x)
    (i : ℕ) (hi : i ∈ σ \ (p.active_set x)) : ∃ (t_ : ℝ), t_ > 0 ∧
    (∀ t ∈ Icc 0 t_, 0 < p.inequality_constraints i (x + t • v)) := by
  obtain ⟨hiσ, hia⟩ := Finset.mem_sdiff.mp hi
  have hnz : p.inequality_constraints i x ≠ 0 := by
    intro hz
    exact hia (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiσ, hz⟩))
  have hpos : 0 < p.inequality_constraints i x :=
    lt_of_le_of_ne (hx.2.2 i hiσ) (Ne.symm hnz)
  have hp : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have hpath : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa only [zero_smul, add_zero] using hpath.tendsto (0 : ℝ)
  have hq := hp.eventually ((conti i hiσ).continuousAt.eventually_const_lt hpos)
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hq
  refine ⟨ε, hε, fun t ht => hball ?_⟩
  simpa [Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg ht.1] using ht.2

lemma exist_forall_forall_exist (P : ℕ → ℝ → Prop) (s : Finset ℕ) (hs : s.Nonempty)
    (h : ∀ i ∈ s, ∃ tm > (0 : ℝ), ∀ t ∈ Icc 0 tm, P i t) :
    ∃ tm > (0 : ℝ), ∀ t ∈ Icc 0 tm, ∀ i ∈ s, P i t := by
  have hall : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i ∈ s, ∀ t ∈ Icc 0 r, P i t := by
    apply (Filter.eventually_all_finset _).mpr
    intro i hi
    obtain ⟨r, hr, hri⟩ := h i hi
    filter_upwards [eventually_lt_nhds hr] with u hu
    intro t ht
    exact hri t ⟨ht.1, ht.2.trans hu.le⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hall
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  exact ⟨ε / 2, half_pos hε, fun t ht i hi => hball hmem i hi t ht⟩

theorem inactive_constraint (x v : E) (hx : x ∈ p.FeasSet)
    (conti : ∀ i ∈ σ, ContDiffAt ℝ (1 : ℕ) (inequality_constraints p i) x) :
    ∃ (t_ : ℝ), t_ > 0 ∧
      (∀ t ∈ Icc 0 t_, ∀ i ∈ σ \ (p.active_set x),
        0 < p.inequality_constraints i (x + t • v)) := by
  by_cases hs : (σ \ p.active_set x).Nonempty
  · exact exist_forall_forall_exist _ _ hs (fun i hi =>
      inactive_constraint_one x v hx conti i hi)
  · refine ⟨1, zero_lt_one, fun t ht i hi => ?_⟩
    exact False.elim (hs ⟨i, hi⟩)
end OptlibRecovery.Constrained

namespace OptlibRecovery.Constrained
open Constrained_OptimizationProblem InnerProductSpace Matrix
variable {n : ℕ} {τ σ : Finset ℕ}
variable {p : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ}

lemma LICQ_mlen (x : EuclideanSpace ℝ (Fin n)) (LIx : p.LICQ x)
    {m : ℕ} (meq : m = (p.active_set x).card) : m ≤ n := by
  have h := LinearIndependent.fintype_card_le_finrank LIx
  simpa [meq] using h

-- The legacy statement uses coordinate coercions. Explicit ofLp records those
-- coordinates under the modern WithLp representation.
lemma LICQ_Axfullrank (x : EuclideanSpace ℝ (Fin n)) (LIx : p.LICQ x)
    {M : Matrix (p.active_set x) (Fin n) ℝ}
    (eq : M = fun i : p.active_set x => if i.1 ∈ τ then
      (gradient (p.equality_constraints i) x).ofLp else
      (gradient (p.inequality_constraints i) x).ofLp) :
    Matrix.rank M = Fintype.card (p.active_set x) := by
  subst M
  have h := LIx.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
    (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).injective)
  apply LinearIndependent.rank_matrix
  simpa only [Function.comp_def, WithLp.coe_linearEquiv, apply_ite] using h

lemma mulVec_eq_toEuclidean {s : Type*} (M : Matrix s (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    M *ᵥ y.ofLp = ((toEuclideanLin M) y).ofLp := by
  rfl

lemma inj_iff_full_finrank {s t : Type*} {M : Matrix s t ℝ} [Fintype s] [Fintype t]
    (hn : Fintype.card s = Fintype.card t) :
    M.rank = Fintype.card s ↔ ∀ (v : t → ℝ), M *ᵥ v = 0 → v = 0 := by
  classical
  rw [← ker_mulVecLin_eq_bot_iff,
    LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank (by simpa using hn.symm),
    Matrix.range_mulVecLin, Matrix.rank_eq_finrank_span_cols]
  constructor
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    simpa using h
  · intro h
    rw [h]
    simp

lemma inj_transpose_iff_inj_of_sq {s t : Type*} {M : Matrix s t ℝ} [Fintype s] [Fintype t]
    (hn : Fintype.card s = Fintype.card t) :
    (∀ (v : s → ℝ), Mᵀ *ᵥ v = 0 → v = 0) ↔
      (∀ (v : t → ℝ), M *ᵥ v = 0 → v = 0) := by
  rw [← inj_iff_full_finrank hn, ← inj_iff_full_finrank hn.symm,
    Matrix.rank_transpose, hn]
end OptlibRecovery.Constrained
