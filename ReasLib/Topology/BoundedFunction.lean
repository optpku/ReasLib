/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Tactic.Linarith
public import ReasLib.Topology.UniformSpace.UniformConvergence

/-!
# Bounded functions and uniform convergence

`BoundedFunction.space` consists of functions whose ranges fit inside a ball in
the metric codomain. Boundedness is preserved by uniformly bounded changes and
by uniform limits of sequences of bounded functions.

The uniform distance between two bounded functions is the supremum of their
pointwise distances, with value zero on an empty domain. For sequences of
bounded functions, uniform convergence is equivalent to this distance to the
limit tending to zero. The module also defines the subset of bounded continuous
functions and shows that uniform limits of continuous functions are continuous.
-/

@[expose] public section

namespace BoundedFunction

/-- The set of functions whose values lie at uniformly bounded distance from some codomain point. -/
def space (X Y : Type*) [MetricSpace Y] : Set (X -> Y) :=
  {f : X -> Y | ∃ y0 : Y, ∃ M : ℝ, ∀ x : X, dist (f x) y0 <= M}

/-- A function belongs to the bounded function space if and only if its codomain is nonempty
and its range is bounded. -/
lemma mem_space_iff_nonempty_isBounded_range {X Y : Type*} [MetricSpace Y]
    (f : X → Y) : f ∈ space X Y ↔ Nonempty Y ∧ Bornology.IsBounded (Set.range f) := by
  constructor
  · rintro ⟨y0, M, hM⟩
    refine ⟨⟨y0⟩, (Metric.isBounded_iff_subset_closedBall y0).2 ⟨M, ?_⟩⟩
    rintro _ ⟨x, rfl⟩
    exact hM x
  · rintro ⟨⟨y0⟩, hf⟩
    rcases (Metric.isBounded_iff_subset_closedBall y0).1 hf with ⟨M, hM⟩
    exact ⟨y0, M, fun x => hM ⟨x, rfl⟩⟩

/-- A function belongs to the bounded function space if and only if all its values
lie in an open ball of positive radius. -/
lemma mem_space_iff_exists_pos {X Y : Type*} [MetricSpace Y] (f : X → Y) :
    f ∈ space X Y ↔ ∃ y0 : Y, ∃ R : ℝ, 0 < R ∧ ∀ x, dist (f x) y0 < R := by
  constructor
  · rintro ⟨y0, M, hM⟩
    refine ⟨y0, max M 0 + 1, ?_, ?_⟩
    · linarith [le_max_right M 0]
    · intro x
      linarith [hM x, le_max_left M 0]
  · rintro ⟨y0, R, _, hR⟩
    exact ⟨y0, R, fun x => (hR x).le⟩

/-- A function at uniformly bounded distance from a bounded function is bounded. -/
lemma mem_space_of_dist_le {X Y : Type*} [MetricSpace Y]
    {f g : X → Y} {C : ℝ} (hg : g ∈ space X Y)
    (hfg : ∀ x, dist (f x) (g x) ≤ C) : f ∈ space X Y := by
  rcases hg with ⟨y0, M, hM⟩
  refine ⟨y0, C + M, fun x => ?_⟩
  exact (dist_triangle (f x) (g x) y0).trans (add_le_add (hfg x) (hM x))

/-- A uniform limit of bounded functions is bounded. -/
lemma mem_space_of_tendstoUniformly {X Y : Type*} [MetricSpace Y]
    {fseq : ℕ → X → Y} {f : X → Y}
    (h_unif : TendstoUniformly fseq f Filter.atTop)
    (hbounded : ∀ n, fseq n ∈ space X Y) : f ∈ space X Y := by
  have h := Metric.tendstoUniformly_iff.1 h_unif 1 zero_lt_one
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  exact mem_space_of_dist_le (hbounded N) (fun x => (hN N le_rfl x).le)

/-- The supremum of the pointwise distances between two bounded functions,
with value zero on an empty domain. -/
noncomputable def uniformDist (X Y : Type*) [MetricSpace Y]
    (f g : {f : X → Y // f ∈ space X Y}) : ℝ := by
  classical
  exact if _ : IsEmpty X then 0 else
    sSup (Set.range (fun x : X => dist (f.1 x) (g.1 x)))

/-- The set of continuous functions whose values lie at uniformly bounded distance
from some codomain point. -/
def continuousSpace (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    Set (X → Y) :=
  {f : X → Y | f ∈ space X Y ∧ Continuous f}

/-- The pointwise distances between two bounded functions form a set bounded above. -/
lemma bddAbove_range_dist
    {X Y : Type*} [MetricSpace Y]
    (f g : {f : X → Y // f ∈ space X Y}) :
    BddAbove (Set.range (fun x : X => dist (f.1 x) (g.1 x))) := by
  rcases f.property with ⟨y1, M1, h1⟩
  rcases g.property with ⟨y2, M2, h2⟩
  refine ⟨M1 + dist y1 y2 + M2, ?_⟩
  intro y hy
  rcases hy with ⟨x, rfl⟩
  have htriangle :
      dist (f.1 x) (g.1 x) ≤ dist (f.1 x) y1 + dist y1 y2 + dist y2 (g.1 x) :=
    dist_triangle4 (f.1 x) y1 y2 (g.1 x)
  have h1' : dist (f.1 x) y1 ≤ M1 := h1 x
  have h2' : dist (g.1 x) y2 ≤ M2 := h2 x
  have h2'' : dist y2 (g.1 x) ≤ M2 := by
    simpa [dist_comm] using h2'
  have hsum :
      dist (f.1 x) y1 + dist y1 y2 + dist y2 (g.1 x) ≤ M1 + dist y1 y2 + M2 := by
    linarith
  exact le_trans htriangle hsum

/-- Every pointwise distance is at most the uniform distance on a nonempty domain. -/
lemma dist_le_uniformDist
    {X Y : Type*} [MetricSpace Y] (hX : ¬ IsEmpty X)
    (f g : {f : X → Y // f ∈ space X Y}) (x : X) :
    dist (f.1 x) (g.1 x) ≤ uniformDist X Y f g := by
  classical
  have hbdd :
      BddAbove (Set.range (fun x : X => dist (f.1 x) (g.1 x))) :=
    bddAbove_range_dist (X := X) (Y := Y) f g
  have hle :
      dist (f.1 x) (g.1 x) ≤
        sSup (Set.range (fun x : X => dist (f.1 x) (g.1 x))) :=
    le_csSup hbdd ⟨x, rfl⟩
  simpa [uniformDist, hX] using hle

/-- A common upper bound on all pointwise distances bounds the uniform distance
on a nonempty domain. -/
lemma uniformDist_le_of_forall_dist_le
    {X Y : Type*} [MetricSpace Y] (hX : ¬ IsEmpty X)
    (f g : {f : X → Y // f ∈ space X Y}) (R : ℝ)
    (hR : ∀ x : X, dist (f.1 x) (g.1 x) ≤ R) :
    uniformDist X Y f g ≤ R := by
  classical
  have hbdd :
      BddAbove (Set.range (fun x : X => dist (f.1 x) (g.1 x))) :=
    bddAbove_range_dist (X := X) (Y := Y) f g
  have hX' : Nonempty X := by
    by_contra hX'
    have hX'' : IsEmpty X := by
      refine ⟨?_⟩
      intro x
      exact hX' ⟨x⟩
    exact hX hX''
  classical
  let x0 : X := Classical.choice hX'
  have hnonempty : (Set.range (fun x : X => dist (f.1 x) (g.1 x))).Nonempty := by
    refine ⟨dist (f.1 x0) (g.1 x0), ?_⟩
    exact ⟨x0, rfl⟩
  have hsup :
      sSup (Set.range (fun x : X => dist (f.1 x) (g.1 x))) ≤ R := by
    refine csSup_le (s := Set.range (fun x : X => dist (f.1 x) (g.1 x)))
      (a := R) (h₁ := hnonempty) ?_
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact hR x
  simpa [uniformDist, hX] using hsup

/-- The uniform distance between bounded functions is nonnegative. -/
lemma uniformDist_nonneg
    {X Y : Type*} [MetricSpace Y]
    (f g : {f : X → Y // f ∈ space X Y}) :
    0 ≤ uniformDist X Y f g := by
  classical
  by_cases hX : IsEmpty X
  · simp [uniformDist, hX]
  · have hX' : Nonempty X := by
      by_contra hX'
      have hX'' : IsEmpty X := by
        refine ⟨?_⟩
        intro x
        exact hX' ⟨x⟩
      exact hX hX''
    classical
    let x0 : X := Classical.choice hX'
    have hle :
        dist (f.1 x0) (g.1 x0) ≤ uniformDist X Y f g :=
      dist_le_uniformDist (X := X) (Y := Y) hX f g x0
    exact le_trans (dist_nonneg) hle

/-- A sequence of bounded functions converges in uniform distance if and only if
it converges uniformly as a sequence of ordinary functions. -/
theorem tendsto_uniformDist_iff_tendstoUniformly
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (fseq : ℕ → {f : X → Y // f ∈ space X Y})
    (f : {f : X → Y // f ∈ space X Y}) :
    (Filter.Tendsto (fun n => uniformDist X Y (fseq n) f)
      Filter.atTop (nhds (0 : ℝ))) ↔
      TendstoUniformly (fun n => (fseq n).1) f.1 Filter.atTop := by
  classical
  by_cases hX : IsEmpty X
  · constructor
    · intro _
      refine (Metric.tendstoUniformly_iff).2 ?_
      intro ε hε
      refine Filter.eventually_atTop.2 ?_
      refine ⟨0, ?_⟩
      intro n hn x
      exact hX.elim x
    · intro _
      have hconst :
          Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_const_nhds
      simpa [uniformDist, hX] using hconst
  · constructor
    · intro hT
      refine (Metric.tendstoUniformly_iff).2 ?_
      intro ε hε
      rcases (Metric.tendsto_atTop.1 hT) ε hε with ⟨N, hN⟩
      refine Filter.eventually_atTop.2 ?_
      refine ⟨N, ?_⟩
      intro n hn x
      have hn' : dist (uniformDist X Y (fseq n) f) (0 : ℝ) < ε := hN n hn
      have hle' :
          dist ((fseq n).1 x) (f.1 x) ≤ uniformDist X Y (fseq n) f :=
        dist_le_uniformDist
          (X := X) (Y := Y) hX (fseq n) f x
      have hle :
          dist (f.1 x) ((fseq n).1 x) ≤ uniformDist X Y (fseq n) f := by
        simpa [dist_comm] using hle'
      have hnonneg :
          0 ≤ uniformDist X Y (fseq n) f :=
        uniformDist_nonneg (X := X) (Y := Y) (fseq n) f
      have hlt :
          uniformDist X Y (fseq n) f < ε := by
        simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hn'
      exact lt_of_le_of_lt hle hlt
    · intro hU
      refine Metric.tendsto_atTop.2 ?_
      intro ε hε
      have hε2 : 0 < ε / 2 := by
        linarith
      have hU' :
          ∀ᶠ n in Filter.atTop, ∀ x : X,
            dist (f.1 x) ((fseq n).1 x) < ε / 2 :=
        (Metric.tendstoUniformly_iff).1 hU (ε / 2) hε2
      rcases Filter.eventually_atTop.1 hU' with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro n hn
      have hle :
          uniformDist X Y (fseq n) f ≤ ε / 2 := by
        have hdist_le : ∀ x : X, dist ((fseq n).1 x) (f.1 x) ≤ ε / 2 := by
          intro x
          have hlt : dist (f.1 x) ((fseq n).1 x) < ε / 2 := hN n hn x
          have hlt' : dist ((fseq n).1 x) (f.1 x) < ε / 2 := by
            simpa [dist_comm] using hlt
          exact le_of_lt hlt'
        exact
          uniformDist_le_of_forall_dist_le
            (X := X) (Y := Y) hX (fseq n) f (ε / 2) hdist_le
      have hhalf : (ε / 2 : ℝ) < ε := by
        linarith
      have hlt :
          uniformDist X Y (fseq n) f < ε :=
        lt_of_le_of_lt hle hhalf
      have hnonneg :
          0 ≤ uniformDist X Y (fseq n) f :=
        uniformDist_nonneg (X := X) (Y := Y) (fseq n) f
      simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hlt

/-- Every bounded continuous function is a bounded function. -/
theorem continuousSpace_subset_space
    (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    continuousSpace X Y ⊆ space X Y := by
  intro f hf
  dsimp [continuousSpace] at hf
  exact hf.1


/-- Uniform convergence of a sequence of continuous functions yields a continuous limit. -/
theorem continuous_of_tendstoUniformly
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (fseq : ℕ → X → Y) (f : X → Y)
    (hcont : ∀ n, Continuous (fseq n))
    (hconv : TendstoUniformly fseq f Filter.atTop) :
    Continuous f := by
  have hFreq : ∃ᶠ n in Filter.atTop, Continuous (fseq n) :=
    Filter.Frequently.of_forall hcont
  exact hconv.continuous hFreq

end BoundedFunction
