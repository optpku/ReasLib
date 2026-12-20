/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Sequences

/-!
# Sequential semicontinuity on subspaces

For an extended-real-valued function on a subtype, sequential lower and upper
semicontinuity compare the value at a point with the liminf and limsup,
respectively, along every sequence converging to that point in the ambient space.
Ordinary semicontinuity on the subtype implies these inequalities. On a
Fréchet–Urysohn subtype, each sequential condition also implies the corresponding
ordinary semicontinuity condition.
-/

@[expose] public section

open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- At a point of a subset, every sequence in the subset converging to that point in
the ambient space has liminf at least the function value there. -/
def LowerSemicontinuousAtSeq (S : Set X)
    (f : S → EReal) (x : S) : Prop :=
  ∀ u : ℕ → S,
    Filter.Tendsto (fun i => (u i : X)) Filter.atTop
      (𝓝 (x : X)) →
      f x ≤ Filter.liminf (fun i => f (u i)) Filter.atTop

/-- In a Fréchet–Urysohn subtype, a set frequently visited near a point contains a sequence
converging to the point in the ambient space. -/
private lemma exists_seq_tendsto_of_frequently
    {S : Set X} [FrechetUrysohnSpace S] {x : S} {s : Set S}
    (h : ∃ᶠ z in 𝓝 x, z ∈ s) :
    ∃ u : ℕ → S, (∀ n, u n ∈ s) ∧
      Filter.Tendsto (fun i => (u i : X)) Filter.atTop
        (𝓝 (x : X)) := by
  have hx : x ∈ closure s := (mem_closure_iff_frequently).2 h
  rcases (mem_closure_iff_seq_limit).1 hx with ⟨u, hu_mem, hu_tend⟩
  refine ⟨u, hu_mem, ?_⟩
  exact (tendsto_subtype_rng (f := u) (x := x)).1 hu_tend

/-- Lower semicontinuity on the subtype implies the sequential liminf inequality. -/
lemma lowerSemicontinuousAtSeq_of_lowerSemicontinuousAt
    (S : Set X) (f : S → EReal) (x : S) :
    LowerSemicontinuousAt f x → LowerSemicontinuousAtSeq S f x := by
  intro hx u hu
  have hx' : f x ≤ Filter.liminf f (𝓝 x) :=
    (lowerSemicontinuousAt_iff_le_liminf (f := f) (x := x)).1 hx
  have hu' : Filter.Tendsto u Filter.atTop (𝓝 x) :=
    (tendsto_subtype_rng (f := u) (x := x)).2 hu
  have hmap : Filter.map u Filter.atTop ≤ 𝓝 x := hu'
  have hlim : Filter.liminf f (𝓝 x) ≤ Filter.liminf f (Filter.map u Filter.atTop) :=
    Filter.liminf_le_liminf_of_le hmap
  have hle : f x ≤ Filter.liminf f (Filter.map u Filter.atTop) :=
    le_trans hx' hlim
  simpa [Filter.liminf, Filter.map_map, Function.comp_def] using hle

/-- On a Fréchet–Urysohn subtype, the sequential liminf inequality implies lower semicontinuity. -/
lemma lowerSemicontinuousAt_of_lowerSemicontinuousAtSeq
    (S : Set X) [FrechetUrysohnSpace S]
    (f : S → EReal) (x : S) :
    LowerSemicontinuousAtSeq S f x → LowerSemicontinuousAt f x := by
  intro hseq y hy
  by_contra hnot
  have hfreq' : ∃ᶠ z in 𝓝 x, ¬ y < f z := (Filter.not_eventually).1 hnot
  have hfreq : ∃ᶠ z in 𝓝 x, f z ≤ y := by
    refine hfreq'.mono ?_
    intro z hz
    exact (lt_or_ge y (f z)).resolve_left hz
  rcases
      exists_seq_tendsto_of_frequently (S := S) (x := x)
        (s := {z : S | f z ≤ y}) hfreq with
    ⟨u, hu_mem, hu_tend⟩
  have hlim : f x ≤ Filter.liminf (fun i => f (u i)) Filter.atTop :=
    hseq u hu_tend
  have hfreq_seq : ∃ᶠ i in Filter.atTop, f (u i) ≤ y :=
    Filter.Frequently.of_forall (fun n => hu_mem n)
  have hlim_le : Filter.liminf (fun i => f (u i)) Filter.atTop ≤ y :=
    Filter.liminf_le_of_frequently_le' hfreq_seq
  have hcontr : f x ≤ y := le_trans hlim hlim_le
  exact (not_lt_of_ge hcontr) hy

/-- On a Fréchet–Urysohn subtype, the sequential liminf criterion is equivalent to
lower semicontinuity at the given point. -/
theorem lowerSemicontinuousAtSeq_iff_lowerSemicontinuousAt
    (S : Set X) [FrechetUrysohnSpace S]
    (f : S → EReal) (x : S) :
    LowerSemicontinuousAtSeq S f x ↔ LowerSemicontinuousAt f x := by
  constructor
  · exact lowerSemicontinuousAt_of_lowerSemicontinuousAtSeq (S := S) (f := f) (x := x)
  · exact lowerSemicontinuousAtSeq_of_lowerSemicontinuousAt (S := S) (f := f) (x := x)

/-- At a point of a subset, every sequence in the subset converging to that point in
the ambient space has limsup at most the function value there. -/
def UpperSemicontinuousAtSeq (S : Set X)
    (f : S → EReal) (x : S) : Prop :=
  ∀ u : ℕ → S,
    Filter.Tendsto (fun i => (u i : X)) Filter.atTop
      (𝓝 (x : X)) →
      f x ≥ Filter.limsup (fun i => f (u i)) Filter.atTop

/-- Upper semicontinuity on the subtype implies the sequential limsup inequality. -/
lemma upperSemicontinuousAtSeq_of_upperSemicontinuousAt
    (S : Set X) (f : S → EReal) (x : S) :
    UpperSemicontinuousAt f x → UpperSemicontinuousAtSeq S f x := by
  intro hx u hu
  have hx' : Filter.limsup f (𝓝 x) ≤ f x :=
    (upperSemicontinuousAt_iff_limsup_le (f := f) (x := x)).1 hx
  have hu' : Filter.Tendsto u Filter.atTop (𝓝 x) :=
    (tendsto_subtype_rng (f := u) (x := x)).2 hu
  have hmap : Filter.map u Filter.atTop ≤ 𝓝 x := hu'
  have hlim : Filter.limsup f (Filter.map u Filter.atTop) ≤ Filter.limsup f (𝓝 x) :=
    Filter.limsup_le_limsup_of_le hmap
  have hle : Filter.limsup f (Filter.map u Filter.atTop) ≤ f x :=
    le_trans hlim hx'
  simpa [Filter.limsup, Filter.map_map, Function.comp_def] using hle

/-- On a Fréchet–Urysohn subtype, the sequential limsup inequality implies upper semicontinuity. -/
lemma upperSemicontinuousAt_of_upperSemicontinuousAtSeq
    (S : Set X) [FrechetUrysohnSpace S]
    (f : S → EReal) (x : S) :
    UpperSemicontinuousAtSeq S f x → UpperSemicontinuousAt f x := by
  intro hseq y hy
  by_contra hnot
  have hfreq' : ∃ᶠ z in 𝓝 x, ¬ f z < y := (Filter.not_eventually).1 hnot
  have hfreq : ∃ᶠ z in 𝓝 x, y ≤ f z := by
    refine hfreq'.mono ?_
    intro z hz
    exact (lt_or_ge (f z) y).resolve_left hz
  rcases
      exists_seq_tendsto_of_frequently (S := S) (x := x)
        (s := {z : S | y ≤ f z}) hfreq with
    ⟨u, hu_mem, hu_tend⟩
  have hlim : Filter.limsup (fun i => f (u i)) Filter.atTop ≤ f x := by
    simpa using (hseq u hu_tend)
  have hfreq_seq : ∃ᶠ i in Filter.atTop, y ≤ f (u i) :=
    Filter.Frequently.of_forall (fun n => hu_mem n)
  have hlim_le : y ≤ Filter.limsup (fun i => f (u i)) Filter.atTop :=
    Filter.le_limsup_of_frequently_le' hfreq_seq
  have hcontr : y ≤ f x := le_trans hlim_le hlim
  exact (not_lt_of_ge hcontr) hy

/-- On a Fréchet–Urysohn subtype, the sequential limsup criterion is equivalent to
upper semicontinuity at the given point. -/
theorem upperSemicontinuousAtSeq_iff_upperSemicontinuousAt
    (S : Set X) [FrechetUrysohnSpace S]
    (f : S → EReal) (x : S) :
    UpperSemicontinuousAtSeq S f x ↔ UpperSemicontinuousAt f x := by
  constructor
  · exact upperSemicontinuousAt_of_upperSemicontinuousAtSeq (S := S) (f := f) (x := x)
  · exact upperSemicontinuousAtSeq_of_upperSemicontinuousAt (S := S) (f := f) (x := x)

/-- On a Fréchet–Urysohn subtype, every convergent sequence has limsup at most the
function value at its limit exactly when the relative neighborhood limsup does. -/
lemma upperSemicontinuousAtSeq_iff_limsup_nhds
    (S : Set X) [FrechetUrysohnSpace S]
    (f : S → EReal) (x : S) :
    UpperSemicontinuousAtSeq S f x ↔
      f x ≥ Filter.limsup (fun y : S => f y) (𝓝 x) := by
  simpa using
    (upperSemicontinuousAtSeq_iff_upperSemicontinuousAt (S := S) (f := f) (x := x)).trans
      (upperSemicontinuousAt_iff_limsup_le (f := f) (x := x))
