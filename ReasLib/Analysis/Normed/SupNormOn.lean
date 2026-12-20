/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Tactic.Linarith

/-!
# Setwise supremum norms and uniform convergence

`supNormOn` takes the real supremum of the pointwise norms on a set. On a compact
set, continuous summands whose supremum norms are summable have partial sums
that converge uniformly to the pointwise series.

For real-valued functions with bounded differences, uniform convergence is
equivalent to convergence of the supremum norm of the error to zero. A sequence
of bounded real-valued functions has a uniform limit exactly when it is Cauchy
in the supremum norm.

## References

* Terence Tao, *Analysis II*, Chapter 3, Section 3.7.
* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 6, Section 6.1.
-/

@[expose] public section

/-- The sup norm of a function on a set, defined as the supremum of `‖f x‖` over the set. -/
noncomputable def supNormOn {α β : Type*} [NormedAddCommGroup β] (s : Set α) (f : α → β) : ℝ :=
  sSup ((fun x => ‖f x‖) '' s)

/-- The setwise sup norm is the real supremum of the image of the pointwise norm. -/
theorem supNormOn_def {α β : Type*} [NormedAddCommGroup β] (s : Set α) (f : α → β) :
    supNormOn s f = sSup ((fun x => ‖f x‖) '' s) := rfl

/-- A pointwise norm is bounded by the setwise sup norm when the norm image is bounded above. -/
theorem norm_le_supNormOn {α β : Type*} [NormedAddCommGroup β]
    {s : Set α} {f : α → β} (hbdd : BddAbove ((fun x => ‖f x‖) '' s))
    {x : α} (hx : x ∈ s) : ‖f x‖ ≤ supNormOn s f :=
  le_csSup hbdd (Set.mem_image_of_mem (fun x => ‖f x‖) hx)

/-- On a compact set, each value of a continuous function has norm at most its setwise sup norm. -/
theorem IsCompact.norm_le_supNormOn {α β : Type*} [TopologicalSpace α]
    [NormedAddCommGroup β] {s : Set α} (hs : IsCompact s) {f : α → β}
    (hf : ContinuousOn f s) {x : α} (hx : x ∈ s) : ‖f x‖ ≤ supNormOn s f :=
  _root_.norm_le_supNormOn (hs.image_of_continuousOn hf.norm).bddAbove hx

/-- Continuous summands on a compact set with summable setwise sup norms have uniformly convergent partial sums. -/
theorem tendstoUniformlyOn_tsum_nat_of_summable_supNormOn {α β : Type*}
    [TopologicalSpace α] [NormedAddCommGroup β] [CompleteSpace β]
    {s : Set α} (hs : IsCompact s) (f : ℕ → α → β)
    (hf : ∀ n, ContinuousOn (f n) s) (hsum : Summable (fun n => supNormOn s (f n))) :
    TendstoUniformlyOn (fun N x => (Finset.range N).sum (fun n => f n x))
      (fun x => tsum (fun n => f n x)) Filter.atTop s := by
  exact tendstoUniformlyOn_tsum_nat hsum (fun n x hx => hs.norm_le_supNormOn (hf n) hx)


open Filter
open scoped Topology

/-- The setwise supremum norm is nonnegative, including on empty sets and unbounded images. -/
theorem supNormOn_nonneg {α β : Type*} [NormedAddCommGroup β]
    (s : Set α) (f : α → β) : 0 ≤ supNormOn s f := by
  apply Real.sSup_nonneg
  rintro y ⟨x, hx, rfl⟩
  exact norm_nonneg _

/-- A nonnegative bound on all pointwise norms bounds the setwise supremum norm. -/
theorem supNormOn_le {α β : Type*} [NormedAddCommGroup β]
    {s : Set α} {f : α → β} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ s, ‖f x‖ ≤ C) : supNormOn s f ≤ C := by
  apply Real.sSup_le _ hC
  rintro y ⟨x, hx, rfl⟩
  exact h x hx

/-- Uniform convergence of real-valued functions is equivalent to convergence to zero of the
setwise supremum norms of their differences when each difference has bounded absolute image. -/
theorem tendstoUniformly_iff_supNormOn_tendsto_zero {S : Type*}
    (f : ℕ → S → ℝ) (g : S → ℝ)
    (hbounded : ∀ n, BddAbove ((fun x => |f n x - g x|) '' (Set.univ : Set S))) :
    TendstoUniformly f g atTop ↔
      Tendsto (fun n => supNormOn (Set.univ : Set S) (fun x => f n x - g x))
        atTop (𝓝 0) := by
  constructor
  · intro h
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((Metric.tendstoUniformly_iff.1 h) (ε / 2) (by linarith))
    refine ⟨N, fun n hn => ?_⟩
    have hb : supNormOn (Set.univ : Set S) (fun x => f n x - g x) ≤ ε / 2 := by
      apply supNormOn_le (by linarith)
      intro x hx
      apply le_of_lt
      simpa only [Real.norm_eq_abs, Real.dist_eq, abs_sub_comm] using hN n hn x
    have hnonneg := supNormOn_nonneg (Set.univ : Set S) (fun x => f n x - g x)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using
      (show supNormOn (Set.univ : Set S) (fun x => f n x - g x) < ε by linarith)
  · intro h
    apply Metric.tendstoUniformly_iff.2
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h ε hε
    refine eventually_atTop.2 ⟨N, fun n hn x => ?_⟩
    have hb : |f n x - g x| ≤ supNormOn (Set.univ : Set S) (fun x => f n x - g x) := by
      exact norm_le_supNormOn (f := fun x => f n x - g x)
        (by simpa only [Real.norm_eq_abs] using hbounded n)
        (Set.mem_univ x)
    have hnonneg := supNormOn_nonneg (Set.univ : Set S) (fun x => f n x - g x)
    have hlt : supNormOn (Set.univ : Set S) (fun x => f n x - g x) < ε := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using hN n hn
    simpa only [Real.dist_eq, abs_sub_comm] using lt_of_le_of_lt hb hlt

/-- A real-valued function sequence is supremum-norm Cauchy if its pairwise differences have
arbitrarily small setwise supremum norms beyond a common index. -/
def SupNormCauchy {S : Type*} (f : ℕ → S → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N,
    supNormOn (Set.univ : Set S) (fun x => f m x - f k x) < ε

/-- The supremum-norm Cauchy condition is the epsilon condition on all pairs of late indices. -/
theorem supNormCauchy_def {S : Type*} (f : ℕ → S → ℝ) :
    SupNormCauchy f ↔
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N,
        supNormOn (Set.univ : Set S) (fun x => f m x - f k x) < ε := Iff.rfl

/-- For individually bounded real-valued functions, the supremum-norm Cauchy condition is
 equivalent to the uniform Cauchy condition on the whole domain. -/
theorem supNormCauchy_iff_uniformCauchySeqOn {S : Type*} (f : ℕ → S → ℝ)
    (hbounded : ∀ n, BddAbove ((fun x => |f n x|) '' (Set.univ : Set S))) :
    SupNormCauchy f ↔ UniformCauchySeqOn f atTop Set.univ := by
  have hdiff : ∀ m k, BddAbove ((fun x => ‖f m x - f k x‖) '' (Set.univ : Set S)) := by
    intro m k
    obtain ⟨M, hM⟩ := hbounded m
    obtain ⟨K, hK⟩ := hbounded k
    refine ⟨M + K, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    have hm : |f m x| ≤ M := hM ⟨x, Set.mem_univ x, rfl⟩
    have hk : |f k x| ≤ K := hK ⟨x, Set.mem_univ x, rfl⟩
    have ht : |f m x - f k x| ≤ |f m x| + |f k x| := by
      simpa using abs_sub_le (f m x) 0 (f k x)
    simpa only [Real.norm_eq_abs] using ht.trans (add_le_add hm hk)
  rw [Metric.uniformCauchySeqOn_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun m hm k hk x hx => ?_⟩
    have hb := norm_le_supNormOn (hdiff m k) (Set.mem_univ x)
    simpa only [Real.norm_eq_abs, Real.dist_eq] using lt_of_le_of_lt hb (hN m hm k hk)
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (by linarith)
    refine ⟨N, fun m hm k hk => ?_⟩
    have hb : supNormOn (Set.univ : Set S) (fun x => f m x - f k x) ≤ ε / 2 := by
      apply supNormOn_le (by linarith)
      intro x hx
      exact le_of_lt (by simpa only [Real.dist_eq, Real.norm_eq_abs] using hN m hm k hk x hx)
    linarith

/-- A sequence of individually bounded real-valued functions is supremum-norm Cauchy if and
only if it converges uniformly to a real-valued function. -/
theorem supNormCauchy_iff_exists_tendstoUniformly {S : Type*} (f : ℕ → S → ℝ)
    (hbounded : ∀ n, BddAbove ((fun x => |f n x|) '' (Set.univ : Set S))) :
    SupNormCauchy f ↔ ∃ g : S → ℝ, TendstoUniformly f g atTop := by
  classical
  rw [supNormCauchy_iff_uniformCauchySeqOn f hbounded]
  constructor
  · intro h
    have hpoint : ∀ x : S, ∃ l : ℝ, Tendsto (fun n => f n x) atTop (𝓝 l) :=
      fun x => cauchySeq_tendsto_of_complete (h.cauchySeq (Set.mem_univ x))
    choose g hg using hpoint
    exact ⟨g, tendstoUniformlyOn_univ.1
      (h.tendstoUniformlyOn_of_tendsto (fun x hx => hg x))⟩
  · rintro ⟨g, hg⟩
    exact (tendstoUniformlyOn_univ.2 hg).uniformCauchySeqOn
