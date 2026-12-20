/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Tactic.Linarith

/-!
# Uniform convergence and passage to limits

Uniform limits along a nontrivial filter preserve continuity at a point. If the approximating
functions are continuous and the evaluation points converge, the resulting values converge to
the value of the uniform limit at the limiting point.

Suppose a sequence of metric-valued functions converges uniformly and each function has a limit
along the same nontrivial filter on the domain. These individual limits form a Cauchy sequence.
If the codomain is complete, that sequence and the uniform limit along the domain filter
converge to the same value.
-/

@[expose] public section

open scoped Topology
open Filter

/-- A uniform limit of functions continuous at a point is continuous at that point. -/
theorem TendstoUniformly.continuousAt
    {ι X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    {p : Filter ι} [p.NeBot] {F : ι → X → Y} {f : X → Y}
    (h : TendstoUniformly F f p) (x : X) (hc : ∀ i, ContinuousAt (F i) x) :
    ContinuousAt f x := by
  exact h.tendsto_of_eventually_tendsto (Eventually.of_forall hc) (h.tendsto_at x)

/-- The limits along a nontrivial filter of a uniformly convergent sequence of functions
form a Cauchy sequence. -/
theorem TendstoUniformly.cauchySeq_of_tendsto
    {A Y : Type*} [MetricSpace Y] {fseq : ℕ → A → Y} {f : A → Y}
    (h_unif : TendstoUniformly fseq f atTop) {F : Filter A} (hF : F.NeBot)
    (ℓ : ℕ → Y) (hlim : ∀ n, Tendsto (fseq n) F (𝓝 (ℓ n))) :
    CauchySeq ℓ := by
  have h_unif' :
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : A, dist (f x) (fseq n x) < ε :=
    (Metric.tendstoUniformly_iff (F := fseq) (f := f) (p := atTop)).1 h_unif
  refine (Metric.cauchySeq_iff (u := ℓ)).2 ?_
  intro ε hε
  have hε4 : 0 < ε / 4 := by
    linarith
  have h_eventually := h_unif' (ε / 4) hε4
  rcases (Filter.eventually_atTop.1 h_eventually) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hlimm :
      {x : A | dist (fseq m x) (ℓ m) < ε / 4} ∈ F :=
    Metric.tendsto_nhds.1 (hlim m) (ε / 4) hε4
  have hlimn :
      {x : A | dist (fseq n x) (ℓ n) < ε / 4} ∈ F :=
    Metric.tendsto_nhds.1 (hlim n) (ε / 4) hε4
  have hS :
      {x : A | dist (fseq m x) (ℓ m) < ε / 4} ∩
        {x : A | dist (fseq n x) (ℓ n) < ε / 4} ∈ F :=
    Filter.inter_mem hlimm hlimn
  rcases hF.nonempty_of_mem hS with ⟨x, hx⟩
  have hxm : dist (fseq m x) (ℓ m) < ε / 4 := hx.1
  have hxn : dist (fseq n x) (ℓ n) < ε / 4 := hx.2
  have hxm' : dist (ℓ m) (fseq m x) < ε / 4 := by
    simpa [dist_comm] using hxm
  have hfm : dist (f x) (fseq m x) < ε / 4 := hN m hm x
  have hfn : dist (f x) (fseq n x) < ε / 4 := hN n hn x
  have hfm' : dist (fseq m x) (f x) < ε / 4 := by
    simpa [dist_comm] using hfm
  have htriangle1 :
      dist (ℓ m) (ℓ n) ≤ dist (ℓ m) (fseq m x) + dist (fseq m x) (ℓ n) :=
    dist_triangle (ℓ m) (fseq m x) (ℓ n)
  have htriangle2 :
      dist (fseq m x) (ℓ n) ≤ dist (fseq m x) (f x) + dist (f x) (ℓ n) :=
    dist_triangle (fseq m x) (f x) (ℓ n)
  have htriangle3 :
      dist (f x) (ℓ n) ≤ dist (f x) (fseq n x) + dist (fseq n x) (ℓ n) :=
    dist_triangle (f x) (fseq n x) (ℓ n)
  have htotal :
      dist (ℓ m) (ℓ n) ≤ dist (ℓ m) (fseq m x) + dist (fseq m x) (f x) +
          dist (f x) (fseq n x) + dist (fseq n x) (ℓ n) := by
    linarith [htriangle1, htriangle2, htriangle3]
  have hsum :
      dist (ℓ m) (fseq m x) + dist (fseq m x) (f x) +
          dist (f x) (fseq n x) + dist (fseq n x) (ℓ n) < ε := by
    linarith [hxm', hfm', hfn, hxn]
  exact lt_of_le_of_lt htotal hsum

/-- In a complete metric space, the limits along a nontrivial filter of uniformly
convergent functions converge to the limit of the uniform limit along that filter. -/
theorem TendstoUniformly.exists_tendsto_of_tendsto
    {A Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    {fseq : ℕ → A → Y} {f : A → Y}
    (h_unif : TendstoUniformly fseq f atTop) {F : Filter A} (hF : F.NeBot)
    (ℓ : ℕ → Y) (hlim : ∀ n, Tendsto (fseq n) F (𝓝 (ℓ n))) :
    ∃ l : Y, Tendsto ℓ atTop (𝓝 l) ∧ Tendsto f F (𝓝 l) := by
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (h_unif.cauchySeq_of_tendsto hF ℓ hlim)
  exact ⟨l, hl, h_unif.tendsto_of_eventually_tendsto (Eventually.of_forall hlim) hl⟩

/-- Evaluating uniformly convergent continuous functions along a convergent family
converges to the value of the uniform limit at the limiting point. -/
theorem TendstoUniformly.tendsto_comp_of_continuous
    {ι X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    {p : Filter ι} [p.NeBot] {F : ι → X → Y} {f : X → Y}
    (h : TendstoUniformly F f p) (hc : ∀ i, Continuous (F i))
    {g : ι → X} {x : X} (hg : Tendsto g p (𝓝 x)) :
    Tendsto (fun i => F i (g i)) p (𝓝 (f x)) := by
  exact h.tendsto_comp (h.continuous (Eventually.of_forall hc).frequently).continuousAt hg

section

open Filter
open scoped Topology BigOperators

noncomputable section

/-- A uniform limit along a nontrivial filter of continuous functions is continuous. -/
theorem TendstoUniformly.continuous_of_forall {ι X Y : Type*}
    [TopologicalSpace X] [UniformSpace Y] {p : Filter ι} [p.NeBot]
    {F : ι → X → Y} {f : X → Y}
    (hlim : TendstoUniformly F f p) (hcont : ∀ i, Continuous (F i)) :
    Continuous f := by
  exact hlim.continuous (Filter.Eventually.of_forall hcont).frequently

end

end
