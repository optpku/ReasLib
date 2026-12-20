/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Sequences
public import Mathlib.Data.Set.Restrict
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Tactic

/-!
# Limits of functions along subsets of a metric space

Limits of a function defined on a subset of a metric space at a point, the punctured
variant that excludes the base point, and the extension of the function to the subset
with the base point added, together with the sequential, open-set, continuity, and
uniqueness characterizations of such limits.
-/

@[expose] public section

namespace LimitAlongSet

/-- A function `f` on a subset `E` of a metric space has limiting value `L` at `x0` if
`x0` is an adherent point of `E` and every `ε > 0` admits `δ > 0` such that
`dist x x0 < δ` implies `dist (f x) L < ε` for all `x ∈ E`. -/
def IsLimitAlong
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y) : Prop :=
  x0 ∈ closure E ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x : E, dist x.1 x0 < δ → dist (f x) L < ε

/-- A function `f` on a subset `E` of a metric space has punctured limiting value `L` at
`x0` if every `ε > 0` admits `δ > 0` such that every `x ∈ E` with `0 < dist x x0` and
`dist x x0 < δ` satisfies `dist (f x) L < ε`. -/
def IsLimitAlongPunctured
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : E,
    0 < dist x.1 x0 ∧ dist x.1 x0 < δ → dist (f x) L < ε

/-- A point of `E ∪ {x0}` that is different from `x0` belongs to `E`. -/
lemma mem_of_mem_union_singleton_ne
    {X : Type*} (E : Set X) (x0 x : X) (hx : x ∈ E ∪ ({x0} : Set X)) (hx0 : x ≠ x0) :
    x ∈ E := by
  have hx' : x = x0 ∨ x ∈ E := by
    simpa [Set.mem_union, Set.mem_singleton_iff] using hx
  cases hx' with
  | inl hx_eq => exact (hx0 hx_eq).elim
  | inr hxE => exact hxE

/-- The point `x0` belongs to `E ∪ {x0}`. -/
lemma mem_union_singleton_self {X : Type*} (E : Set X) (x0 : X) :
    x0 ∈ E ∪ {x0} := by
  simp

/-- The extension of a function `f : E → Y` to `E ∪ {x0}` that sends `x0` to `L` and
agrees with `f` on `E` away from `x0`. -/
noncomputable def limitExtension
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y) :
    {x : X // x ∈ E ∪ {x0}} → Y := by
  classical
  exact fun x =>
    if hx0 : (x : X) = x0 then
      L
    else
      f ⟨(x : X), mem_of_mem_union_singleton_ne E x0 (x : X) x.property hx0⟩

/-- If `x ∈ E ∪ {x0}` has underlying point `x0`, then `limitExtension E f x0 L x = L`. -/
lemma limitExtension_eq_L_of_eq
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (x : {x : X // x ∈ E ∪ {x0}})
    (hx : (x : X) = x0) :
    limitExtension E f x0 L x = L := by
  unfold limitExtension
  simp [hx]

/-- Away from the base point, the limit extension equals the original function. -/
lemma limitExtension_eq_f_of_ne
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (x : {x : X // x ∈ E ∪ {x0}}) (hx : (x : X) ≠ x0) :
    limitExtension E f x0 L x =
      f ⟨(x : X), mem_of_mem_union_singleton_ne E x0 (x : X) x.property hx⟩ := by
  unfold limitExtension
  simp [hx]

/-- A punctured limit along `E` is equivalent to convergence of `f` along every sequence
in `E` that converges to `x0` and avoids `x0`. -/
lemma IsLimitAlongPunctured_iff_sequence
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y) :
    IsLimitAlongPunctured E f x0 L ↔
      (∀ x : ℕ → E,
        Filter.Tendsto (fun n => (x n : X)) Filter.atTop (nhds x0) →
        (∀ n, (x n : X) ≠ x0) →
          Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds L)) := by
  constructor
  · intro hpunct x hx_tendsto hx_ne
    refine (Metric.tendsto_atTop).2 ?_
    intro ε ε_pos
    rcases hpunct ε ε_pos with ⟨δ, δ_pos, hδ⟩
    rcases (Metric.tendsto_atTop.1 hx_tendsto δ δ_pos) with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hn
    have hdist : dist (x n : X) x0 < δ := hN n hn
    have hpos : (0 : ℝ) < dist (x n : X) x0 := dist_pos.2 (hx_ne n)
    exact hδ (x n) ⟨hpos, hdist⟩
  · intro hseq
    classical
    by_contra hpunct
    simp [IsLimitAlongPunctured] at hpunct
    push Not at hpunct
    rcases hpunct with ⟨ε, ε_pos, hε⟩
    have hchoice :
        ∀ n : ℕ, ∃ x : X,
          x ≠ x0 ∧ dist x x0 < (1 / ((n : ℕ) + 1)) ∧
            ∃ hxE : x ∈ E, ε ≤ dist (f ⟨x, hxE⟩) L := by
      intro n
      have hpos' : (0 : ℝ) < ((n : ℕ) + 1) := by
        exact_mod_cast (Nat.succ_pos n)
      have hpos : (0 : ℝ) < (1 / ((n : ℕ) + 1)) := by
        exact one_div_pos.mpr hpos'
      exact hε (1 / ((n : ℕ) + 1)) hpos
    choose x hx using hchoice
    have hxE_exists :
        ∀ n : ℕ, ∃ hxE : x n ∈ E, ε ≤ dist (f ⟨x n, hxE⟩) L := by
      intro n
      exact (hx n).2.2
    choose hxE hxE_ge using hxE_exists
    let xE : ℕ → E := fun n => ⟨x n, hxE n⟩
    have hx_tendsto : Filter.Tendsto (fun n => (xE n : X)) Filter.atTop (nhds x0) := by
      refine (Metric.tendsto_atTop).2 ?_
      intro δ δ_pos
      rcases exists_nat_one_div_lt δ_pos with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro n hn
      have hdist : dist (xE n : X) x0 < (1 / ((n : ℕ) + 1)) := by
        simpa using (hx n).2.1
      have hNpos : (0 : ℝ) < ((N : ℕ) + 1) := by
        exact_mod_cast (Nat.succ_pos N)
      have hle' : ((N : ℕ) + 1 : ℝ) ≤ ((n : ℕ) + 1 : ℝ) := by
        exact_mod_cast (Nat.succ_le_succ hn)
      have hle :
          (1 / ((n : ℕ) + 1) : ℝ) ≤ (1 / ((N : ℕ) + 1)) :=
        one_div_le_one_div_of_le hNpos hle'
      have hdist' : dist (xE n : X) x0 < (1 / ((N : ℕ) + 1)) :=
        lt_of_lt_of_le hdist hle
      exact lt_of_lt_of_le hdist' (le_of_lt hN)
    have hx_ne : ∀ n, (xE n : X) ≠ x0 := by
      intro n
      exact (hx n).1
    have hfx_tendsto :
        Filter.Tendsto (fun n => f (xE n)) Filter.atTop (nhds L) :=
      hseq xE hx_tendsto hx_ne
    have hnot_tendsto :
        ¬ Filter.Tendsto (fun n => f (xE n)) Filter.atTop (nhds L) := by
      intro h_tendsto
      rcases (Metric.tendsto_atTop.1 h_tendsto ε ε_pos) with ⟨N, hN⟩
      have hdist : dist (f (xE N)) L < ε := hN N (le_rfl)
      exact (not_lt_of_ge (hxE_ge N)) hdist
    exact hnot_tendsto hfx_tendsto

/-- A punctured limit along `E` is equivalent to an open-set condition: for every open
set containing `L` there is an open set containing `x0` such that every point of `E` that
lies in it and is different from `x0` is sent into the given set. -/
lemma IsLimitAlongPunctured_iff_open
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y) :
    IsLimitAlongPunctured E f x0 L ↔
      (∀ V : Set Y, IsOpen V → L ∈ V →
        ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧
          ∀ x : E, x.1 ∈ U → x.1 ≠ x0 → f x ∈ V) := by
  constructor
  · intro hpunct V hV hL
    have hV_nhds : V ∈ nhds L := IsOpen.mem_nhds hV hL
    rcases (Metric.mem_nhds_iff).1 hV_nhds with ⟨ε, ε_pos, hball⟩
    rcases hpunct ε ε_pos with ⟨δ, δ_pos, hδ⟩
    refine ⟨Metric.ball x0 δ, Metric.isOpen_ball, ?_, ?_⟩
    · exact Metric.mem_ball_self δ_pos
    · intro x hxU hx_ne
      have hx_dist : dist (x : X) x0 < δ := by
        simpa [Metric.mem_ball] using hxU
      have hx_pos : (0 : ℝ) < dist (x : X) x0 := dist_pos.2 hx_ne
      have hfx : dist (f x) L < ε := hδ x ⟨hx_pos, hx_dist⟩
      have hx_ball : f x ∈ Metric.ball L ε := by
        simpa [Metric.mem_ball] using hfx
      exact hball hx_ball
  · intro hopen ε ε_pos
    have hV : IsOpen (Metric.ball L ε) := Metric.isOpen_ball
    have hL : L ∈ Metric.ball L ε := Metric.mem_ball_self ε_pos
    rcases hopen (Metric.ball L ε) hV hL with ⟨U, hU_open, hx0U, hU⟩
    have hU_nhds : U ∈ nhds x0 := IsOpen.mem_nhds hU_open hx0U
    rcases (Metric.mem_nhds_iff).1 hU_nhds with ⟨δ, δ_pos, hball⟩
    refine ⟨δ, δ_pos, ?_⟩
    intro x hx
    have hxU' : (x : X) ∈ U := by
      apply hball
      simpa [Metric.mem_ball] using hx.2
    have hx_ne : (x : X) ≠ x0 := dist_pos.1 hx.1
    have hfx : f x ∈ Metric.ball L ε := hU x hxU' hx_ne
    simpa [Metric.mem_ball] using hfx

/-- A punctured limit on a subset of the base-point singleton holds for every value. -/
lemma IsLimitAlongPunctured.of_subset_singleton
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (hE : E ⊆ ({x0} : Set X)) :
    IsLimitAlongPunctured E f x0 L := by
  intro ε _
  refine ⟨1, zero_lt_one, ?_⟩
  intro x hx
  have hx0 : (x : X) = x0 := Set.mem_singleton_iff.mp (hE x.property)
  exact (dist_pos.mp hx.1 hx0).elim

/-- Every sequence in a subset of the base-point singleton that converges to the base
point and avoids it has function values converging to any prescribed value. -/
lemma sequence_condition_of_subset_singleton
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (hE : E ⊆ ({x0} : Set X)) :
    (∀ x : ℕ → E,
      Filter.Tendsto (fun n => (x n : X)) Filter.atTop (nhds x0) →
      (∀ n, (x n : X) ≠ x0) →
        Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds L)) := by
  exact (IsLimitAlongPunctured_iff_sequence E f x0 L).mp
    (IsLimitAlongPunctured.of_subset_singleton E f x0 L hE)

/-- On a subset of the base-point singleton, every neighborhood of a prescribed value
contains the images of all points sufficiently near and distinct from the base point. -/
lemma open_condition_of_subset_singleton
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (hE : E ⊆ ({x0} : Set X)) :
    (∀ V : Set Y, IsOpen V → L ∈ V →
      ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧
        ∀ x : E, x.1 ∈ U → x.1 ≠ x0 → f x ∈ V) := by
  exact (IsLimitAlongPunctured_iff_open E f x0 L).mp
    (IsLimitAlongPunctured.of_subset_singleton E f x0 L hE)

/-- Every point of the extension domain is the base point when the original domain
is contained in its singleton. -/
lemma limitExtension_domain_eq_of_subset_singleton
    {X : Type*} (E : Set X) (x0 : X)
    (hE : E ⊆ ({x0} : Set X)) :
    ∀ x : {x : X // x ∈ E ∪ {x0}}, (x : X) = x0 := by
  intro x
  exact Set.mem_singleton_iff.mp (x.property.elim (fun hx => hE hx) id)

/-- The limit extension is continuous at the base point when the original domain
is contained in the base-point singleton. -/
lemma continuousAt_limitExtension_of_subset_singleton
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (hE : E ⊆ ({x0} : Set X)) :
    ContinuousAt (limitExtension E f x0 L) ⟨x0, mem_union_singleton_self E x0⟩ := by
  have hpos : (0 : ℝ) < (1 : ℝ) := by
    norm_num
  refine
    (Metric.continuousAt_iff
        (f := limitExtension E f x0 L)
        (a := ⟨x0, mem_union_singleton_self E x0⟩)).2 ?_
  intro ε ε_pos
  refine ⟨1, hpos, ?_⟩
  intro x hx
  have hx0 : (x : X) = x0 :=
    limitExtension_domain_eq_of_subset_singleton E x0 hE x
  have hxg : limitExtension E f x0 L x = L :=
    limitExtension_eq_L_of_eq E f x0 L x hx0
  have hx0g :
      limitExtension E f x0 L ⟨x0, mem_union_singleton_self E x0⟩ = L :=
    limitExtension_eq_L_of_eq E f x0 L
      ⟨x0, mem_union_singleton_self E x0⟩ rfl
  have hdist :
      dist (limitExtension E f x0 L x)
        (limitExtension E f x0 L ⟨x0, mem_union_singleton_self E x0⟩) = 0 := by
    simp [hxg, hx0g]
  have hlt :
      dist (limitExtension E f x0 L x)
        (limitExtension E f x0 L ⟨x0, mem_union_singleton_self E x0⟩) < ε := by
    simpa [hdist] using ε_pos
  exact hlt

/-- If `x0` is an accumulation point of `E`, then a continuous function `f : E → Y` takes
the punctured limiting value at `x0`. -/
lemma value_eq_of_puncturedLimit_and_continuousAt
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (hx0cl : x0 ∈ closure (E \ {x0})) :
    IsLimitAlongPunctured E f x0 L →
    ∀ hx0E : x0 ∈ E, ContinuousAt f ⟨x0, hx0E⟩ → f ⟨x0, hx0E⟩ = L := by
  intro hpunct hx0E hcont
  by_contra hne
  have hpos : 0 < dist (f ⟨x0, hx0E⟩) L := dist_pos.2 hne
  have hlimit :
      ∀ ε > 0, dist (f ⟨x0, hx0E⟩) L < ε := by
    intro ε ε_pos
    have ε_half_pos : 0 < ε / 2 := by
      linarith
    rcases hpunct (ε / 2) ε_half_pos with ⟨δ1, δ1_pos, hδ1⟩
    have hcont_εδ :=
      (Metric.continuousAt_iff (f := f) (a := ⟨x0, hx0E⟩)).1 hcont
    rcases hcont_εδ (ε / 2) ε_half_pos with ⟨δ2, δ2_pos, hδ2⟩
    have hδ_pos : (0 : ℝ) < min δ1 δ2 := by
      exact lt_min δ1_pos δ2_pos
    rcases (Metric.mem_closure_iff.1 hx0cl) (min δ1 δ2) hδ_pos with ⟨x, hx_mem, hx_dist⟩
    have hx_dist' : dist x x0 < min δ1 δ2 := by
      simpa [dist_comm] using hx_dist
    have hxE : x ∈ E := hx_mem.1
    have hx_ne : x ≠ x0 := by
      intro hx_eq
      have : x ∈ ({x0} : Set X) := by
        simpa [Set.mem_singleton_iff] using hx_eq
      exact hx_mem.2 this
    let xE : E := ⟨x, hxE⟩
    have hx_dist1 : dist x x0 < δ1 := lt_of_lt_of_le hx_dist' (min_le_left _ _)
    have hx_dist2 : dist x x0 < δ2 := lt_of_lt_of_le hx_dist' (min_le_right _ _)
    have hx_pos : (0 : ℝ) < dist x x0 := dist_pos.2 hx_ne
    have hfxL : dist (f xE) L < ε / 2 := hδ1 xE ⟨hx_pos, hx_dist1⟩
    have hfx0 : dist (f ⟨x0, hx0E⟩) (f xE) < ε / 2 := by
      have hx_dist2' : dist xE ⟨x0, hx0E⟩ < δ2 := by
        simpa using! hx_dist2
      have htmp : dist (f xE) (f ⟨x0, hx0E⟩) < ε / 2 := hδ2 (x := xE) hx_dist2'
      simpa [dist_comm] using! htmp
    have hdist_triangle :
        dist (f ⟨x0, hx0E⟩) L ≤
          dist (f ⟨x0, hx0E⟩) (f xE) + dist (f xE) L :=
      dist_triangle _ _ _
    have hsum_lt : dist (f ⟨x0, hx0E⟩) (f xE) + dist (f xE) L < ε := by
      have hsum :
          dist (f ⟨x0, hx0E⟩) (f xE) + dist (f xE) L < ε / 2 + ε / 2 :=
        add_lt_add hfx0 hfxL
      have hsum' : ε / 2 + ε / 2 = ε := by
        linarith
      simpa [hsum'] using hsum
    exact lt_of_le_of_lt hdist_triangle hsum_lt
  have hhalf_pos : 0 < dist (f ⟨x0, hx0E⟩) L / 2 := by
    linarith
  have hlt : dist (f ⟨x0, hx0E⟩) L < dist (f ⟨x0, hx0E⟩) L / 2 :=
    hlimit _ hhalf_pos
  linarith

/-- For an adherent point `x0` of `E`, the punctured limit of `f` along `E` at `x0` is
equivalent to the sequential criterion; the sequential criterion is equivalent to the
open-set criterion; and the open-set criterion is equivalent to continuity at `x0` of the
extension `limitExtension E f x0 L` together with the forced value of `f` at `x0` when
`x0` is an accumulation point of `E`. -/
theorem limit_along_equiv_sequence_open_continuous
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y) :
    x0 ∈ closure E →
      ((IsLimitAlongPunctured E f x0 L) ↔
        (∀ x : ℕ → E,
          Filter.Tendsto (fun n => (x n : X)) Filter.atTop (nhds x0) →
          (∀ n, (x n : X) ≠ x0) →
            Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds L))) ∧
      ((∀ x : ℕ → E,
          Filter.Tendsto (fun n => (x n : X)) Filter.atTop (nhds x0) →
          (∀ n, (x n : X) ≠ x0) →
            Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds L)) ↔
        (∀ V : Set Y, IsOpen V → L ∈ V →
          ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧
            ∀ x : E, x.1 ∈ U → x.1 ≠ x0 → f x ∈ V)) ∧
      ((∀ V : Set Y, IsOpen V → L ∈ V →
          ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧
            ∀ x : E, x.1 ∈ U → x.1 ≠ x0 → f x ∈ V) ↔
        (ContinuousAt (limitExtension E f x0 L) ⟨x0, mem_union_singleton_self E x0⟩ ∧
          (x0 ∈ closure (E \ {x0}) →
            ∀ hx0E : x0 ∈ E, ContinuousAt f ⟨x0, hx0E⟩ → f ⟨x0, hx0E⟩ = L))) := by
  intro hx0
  have hpunct_seq :=
    IsLimitAlongPunctured_iff_sequence (E := E) (f := f) (x0 := x0) (L := L)
  have hpunct_open :=
    IsLimitAlongPunctured_iff_open (E := E) (f := f) (x0 := x0) (L := L)
  constructor
  · -- (a) ↔ (b)
    exact hpunct_seq
  · constructor
    · -- (b) ↔ (c)
      constructor
      · intro hseq
        exact (hpunct_open).1 ((hpunct_seq).2 hseq)
      · intro hopen
        exact (hpunct_seq).1 ((hpunct_open).2 hopen)
    · -- (c) ↔ (d)
      constructor
      · -- (c) → (d)
        intro hopen
        have hpunct :
            IsLimitAlongPunctured E f x0 L :=
          (hpunct_open).2 hopen
        constructor
        · refine
            (Metric.continuousAt_iff
                (f := limitExtension E f x0 L)
                (a := ⟨x0, mem_union_singleton_self E x0⟩)).2 ?_
          intro ε ε_pos
          rcases hpunct ε ε_pos with ⟨δ, δ_pos, hδ⟩
          refine ⟨δ, δ_pos, ?_⟩
          intro x hx
          by_cases hx0' : (x : X) = x0
          · have hxL :
                limitExtension E f x0 L x = L :=
              limitExtension_eq_L_of_eq E f x0 L x hx0'
            have hx0L :
                limitExtension E f x0 L ⟨x0, mem_union_singleton_self E x0⟩ = L :=
              limitExtension_eq_L_of_eq E f x0 L
                ⟨x0, mem_union_singleton_self E x0⟩ rfl
            have hdist :
                dist (limitExtension E f x0 L x)
                  (limitExtension E f x0 L ⟨x0, mem_union_singleton_self E x0⟩) = 0 := by
              simp [hxL, hx0L]
            have hlt :
                dist (limitExtension E f x0 L x)
                  (limitExtension E f x0 L ⟨x0, mem_union_singleton_self E x0⟩) < ε := by
              simpa [hdist] using ε_pos
            exact hlt
          · have hxE : (x : X) ∈ E :=
              mem_of_mem_union_singleton_ne E x0 (x : X) x.property hx0'
            let xE : E := ⟨(x : X), hxE⟩
            have hxg : limitExtension E f x0 L x = f xE :=
              limitExtension_eq_f_of_ne E f x0 L x hx0'
            have hx0g :
                limitExtension E f x0 L ⟨x0, mem_union_singleton_self E x0⟩ = L :=
              limitExtension_eq_L_of_eq E f x0 L
                ⟨x0, mem_union_singleton_self E x0⟩ rfl
            have hx_dist : dist (x : X) x0 < δ := by
              simpa using! hx
            have hx_pos : (0 : ℝ) < dist (x : X) x0 := dist_pos.2 hx0'
            have hdist_f : dist (f xE) L < ε := hδ xE ⟨hx_pos, hx_dist⟩
            have hdist_g :
                dist (limitExtension E f x0 L x)
                  (limitExtension E f x0 L ⟨x0, mem_union_singleton_self E x0⟩) < ε := by
              simpa [hxg, hx0g] using hdist_f
            exact hdist_g
        · -- extra clause
          intro hx0cl hx0E hcont
          exact
            value_eq_of_puncturedLimit_and_continuousAt
              (E := E) (f := f) (x0 := x0) (L := L) hx0cl hpunct hx0E hcont
      · -- (d) → (c)
        intro hd V hV hL
        rcases hd with ⟨hcont, hfx0⟩
        have hV_nhds : V ∈ nhds L := IsOpen.mem_nhds hV hL
        rcases (Metric.mem_nhds_iff).1 hV_nhds with ⟨ε, ε_pos, hball⟩
        have hcont_εδ :=
          (Metric.continuousAt_iff
              (f := limitExtension E f x0 L)
              (a := ⟨x0, mem_union_singleton_self E x0⟩)).1 hcont
        rcases hcont_εδ ε ε_pos with ⟨δ, δ_pos, hδ⟩
        refine ⟨Metric.ball x0 δ, Metric.isOpen_ball, ?_, ?_⟩
        · exact Metric.mem_ball_self δ_pos
        · intro x hxU hx_ne
          have hx_dist : dist (x : X) x0 < δ := by
            simpa [Metric.mem_ball] using hxU
          have hx_union : (x : X) ∈ E ∪ {x0} := by
            exact Or.inl x.property
          let x' : {x : X // x ∈ E ∪ {x0}} := ⟨x.1, hx_union⟩
          have hx_dist' :
              dist x' ⟨x0, mem_union_singleton_self E x0⟩ < δ := by
            simpa using! hx_dist
          have hdist_g :
              dist (limitExtension E f x0 L x')
                (limitExtension E f x0 L ⟨x0, mem_union_singleton_self E x0⟩) < ε :=
            hδ hx_dist'
          have hx_val : limitExtension E f x0 L x' = f x := by
            exact limitExtension_eq_f_of_ne E f x0 L x' hx_ne
          have hx0_val :
              limitExtension E f x0 L ⟨x0, mem_union_singleton_self E x0⟩ = L := by
            exact limitExtension_eq_L_of_eq E f x0 L
              ⟨x0, mem_union_singleton_self E x0⟩ rfl
          have hdist_f : dist (f x) L < ε := by
            simpa [hx_val, hx0_val] using hdist_g
          have hx_ball : f x ∈ Metric.ball L ε := by
            simpa [Metric.mem_ball] using hdist_f
          exact hball hx_ball

/-- A limit along a subset of a metric space is unique. -/
theorem limit_along_unique
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L M : Y)
    (hL : IsLimitAlong E f x0 L) (hM : IsLimitAlong E f x0 M) :
    L = M := by
  by_contra hne
  have hpos : 0 < dist L M := dist_pos.2 hne
  have hhalf_pos : 0 < dist L M / 2 := by
    linarith
  rcases hL with ⟨hx0cl, hLlim⟩
  rcases hM with ⟨_, hMlim⟩
  rcases hLlim (dist L M / 2) hhalf_pos with ⟨δ1, δ1_pos, hδ1⟩
  rcases hMlim (dist L M / 2) hhalf_pos with ⟨δ2, δ2_pos, hδ2⟩
  have hδ_pos : (0 : ℝ) < min δ1 δ2 := lt_min δ1_pos δ2_pos
  rcases (Metric.mem_closure_iff.1 hx0cl) (min δ1 δ2) hδ_pos with
    ⟨x, hxE, hx_dist⟩
  let xE : E := ⟨x, hxE⟩
  have hx_dist' : dist x x0 < min δ1 δ2 := by
    simpa [dist_comm] using hx_dist
  have hx_dist1 : dist x x0 < δ1 := lt_of_lt_of_le hx_dist' (min_le_left _ _)
  have hx_dist2 : dist x x0 < δ2 := lt_of_lt_of_le hx_dist' (min_le_right _ _)
  have hLx : dist (f xE) L < dist L M / 2 := hδ1 xE hx_dist1
  have hMx : dist (f xE) M < dist L M / 2 := hδ2 xE hx_dist2
  have hLx' : dist L (f xE) < dist L M / 2 := by
    simpa [dist_comm] using hLx
  have htriangle :
      dist L M ≤ dist L (f xE) + dist (f xE) M :=
    dist_triangle _ _ _
  have hsum_lt : dist L (f xE) + dist (f xE) M < dist L M := by
    have hsum :
        dist L (f xE) + dist (f xE) M < dist L M / 2 + dist L M / 2 :=
      add_lt_add hLx' hMx
    have hsum' : dist L M / 2 + dist L M / 2 = dist L M := by
      linarith
    simpa [hsum'] using hsum
  have hlt : dist L M < dist L M := lt_of_le_of_lt htriangle hsum_lt
  exact (lt_irrefl _ hlt)


open Filter Topology

/-- Accumulation in a set is equivalent to adherence to the set with the point removed. -/
lemma accPt_principal_iff_mem_closure_diff
    {X : Type*} [TopologicalSpace X] (S : Set X) (c : X) :
    AccPt c (𝓟 S) ↔ c ∈ closure (S \ {c}) := by
  rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt]

/-- A real accumulation point has another point of the set in every open interval centered there. -/
lemma accPt_principal_iff_Ioo (S : Set ℝ) (c : ℝ) :
    AccPt c (𝓟 S) ↔ ∀ ⦃ε : ℝ⦄, 0 < ε →
      ((Set.Ioo (c - ε) (c + ε) ∩ S) \ {c}).Nonempty := by
  rw [accPt_principal_iff_mem_closure_diff]
  constructor
  · intro hc ε hε
    obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.mp hc ε hε
    have ha : |x - c| < ε := by simpa [Real.dist_eq, abs_sub_comm] using hd
    refine ⟨x, ⟨⟨?_, hx.1⟩, hx.2⟩⟩
    rcases abs_lt.mp ha with ⟨hl, hr⟩
    exact ⟨by linarith, by linarith⟩
  · intro hc
    refine Metric.mem_closure_iff.mpr ?_
    intro ε hε
    obtain ⟨x, ⟨⟨hi, hs⟩, hn⟩⟩ := hc hε
    refine ⟨x, ⟨hs, hn⟩, ?_⟩
    have ha : |x - c| < ε := abs_lt.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
    simpa [Real.dist_eq, abs_sub_comm] using ha

/-- Accumulation at a point is equivalent to a sequence of distinct-from-center set points converging there. -/
lemma accPt_principal_iff_exists_seq_tendsto
    {X : Type*} [MetricSpace X] (S : Set X) (c : X) :
    AccPt c (𝓟 S) ↔ ∃ u : ℕ → X,
      (∀ n, u n ∈ S ∧ u n ≠ c) ∧ Tendsto u atTop (𝓝 c) := by
  rw [accPt_principal_iff_mem_closure_diff, mem_closure_iff_seq_limit]
  simp only [Set.mem_sdiff_singleton]

/-- Every positive radius contains a point of the set different from its accumulation point. -/
lemma exists_mem_near_accPt {S : Set ℝ} {c δ : ℝ}
    (hc : AccPt c (𝓟 S)) (hδ : 0 < δ) :
    ∃ x ∈ S, x ≠ c ∧ |x - c| < δ := by
  obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.mp
    ((accPt_principal_iff_mem_closure_diff S c).mp hc) δ hδ
  exact ⟨x, hx.1, Set.mem_sdiff_singleton.mp hx |>.2,
    by simpa [Real.dist_eq, abs_sub_comm] using hd⟩

/-- A restricted ambient function has a nonvacuous subset limit precisely when the point is adherent and the ambient function converges along that subset. -/
lemma isLimitAlong_restrict_iff_tendsto
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : X → Y) (c : X) (L : Y) :
    IsLimitAlong E (E.domRestrict f) c L ↔
      c ∈ closure E ∧ Tendsto f (𝓝[E] c) (𝓝 L) := by
  unfold IsLimitAlong
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun ε hε => ?_⟩
    obtain ⟨δ, hd, hδ⟩ := h ε hε
    exact ⟨δ, hd, fun x hx hdist => hδ ⟨x, hx⟩ hdist⟩
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun ε hε => ?_⟩
    obtain ⟨δ, hd, hδ⟩ := h ε hε
    exact ⟨δ, hd, fun x hdist => hδ x.property hdist⟩

/-- A nonvacuous limit of the restriction implies convergence of the ambient function along the subset. -/
lemma IsLimitAlong.tendsto_restrict
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {E : Set X} {f : X → Y} {c : X} {L : Y}
    (h : IsLimitAlong E (E.domRestrict f) c L) :
    Tendsto f (𝓝[E] c) (𝓝 L) :=
  ((isLimitAlong_restrict_iff_tendsto E f c L).mp h).2

/-- A punctured real subset limit consists exactly of accumulation and the strict epsilon–delta condition. -/
lemma isLimitAlong_punctured_iff_epsdelta (S : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) :
    IsLimitAlong (S \ {c}) ((S \ {c}).domRestrict f) c L ↔
      AccPt c (𝓟 S) ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ > 0,
          ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → |x - c| < δ → |f x - L| < ε := by
  rw [isLimitAlong_restrict_iff_tendsto,
    ← accPt_principal_iff_mem_closure_diff, Metric.tendsto_nhdsWithin_nhds]
  simp only [Set.mem_sdiff_singleton, Real.dist_eq, and_imp]

/-- A subset limit is equivalent to adherence and convergence along every sequence in the subset. -/
lemma isLimitAlong_iff_sequence
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (c : X) (L : Y) :
    IsLimitAlong E f c L ↔ c ∈ closure E ∧
      ∀ u : ℕ → E, Tendsto (fun n => (u n : X)) atTop (𝓝 c) →
        Tendsto (fun n => f (u n)) atTop (𝓝 L) := by
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun u hu => Metric.tendsto_atTop.mpr ?_⟩
    intro ε hε
    obtain ⟨δ, hd, hδ⟩ := h ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu δ hd
    exact ⟨N, fun n hn => hδ (u n) (hN n hn)⟩
  · rintro ⟨hc, hseq⟩
    refine ⟨hc, ?_⟩
    intro ε hε
    classical
    by_contra hfail
    have hbad : ∀ δ > 0, ∃ x : E, dist x.1 c < δ ∧ ε ≤ dist (f x) L := by
      intro δ hd
      have : ¬ ∀ x : E, dist x.1 c < δ → dist (f x) L < ε :=
        fun h => hfail ⟨δ, hd, h⟩
      obtain ⟨x, hx⟩ := not_forall.mp this
      obtain ⟨hdist, hfar⟩ := Classical.not_imp.mp hx
      exact ⟨x, hdist, le_of_not_gt hfar⟩
    have hpos : ∀ n : ℕ, 0 < (1 : ℝ) / (n + 1) :=
      fun n => one_div_pos.mpr (by positivity)
    choose u hu using fun (n : ℕ) => hbad ((1 : ℝ) / (n + 1)) (hpos n)
    have hu_lim : Tendsto (fun n => (u n : X)) atTop (𝓝 c) := by
      refine Metric.tendsto_atTop.mpr ?_
      intro δ hd
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hd
      refine ⟨N, fun n hn => lt_of_lt_of_le (hu n).1 ?_⟩
      exact (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < N + 1)
        (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hseq u hu_lim) ε hε
    exact (not_lt_of_ge (hu N).2) (hN N le_rfl)

namespace IsLimitAlong

variable {X : Type*} [MetricSpace X] {E : Set X} {c : X}

/-- Pointwise order between two real functions on a subset is preserved by their nonvacuous limits. -/
lemma le {f g : E → ℝ} {Lf Lg : ℝ}
    (hf : IsLimitAlong E f c Lf) (hg : IsLimitAlong E g c Lg)
    (hfg : ∀ x, f x ≤ g x) : Lf ≤ Lg := by
  obtain ⟨u, hu, hc⟩ := mem_closure_iff_seq_limit.mp hf.1
  let v : ℕ → E := fun n => ⟨u n, hu n⟩
  exact le_of_tendsto_of_tendsto'
    ((isLimitAlong_iff_sequence E f c Lf).mp hf |>.2 v hc)
    ((isLimitAlong_iff_sequence E g c Lg).mp hg |>.2 v hc)
    (fun n => hfg (v n))

/-- A real limit remains in any closed interval that contains all function values. -/
lemma mem_Icc {f : E → ℝ} {L a b : ℝ}
    (hf : IsLimitAlong E f c L) (hb : ∀ x, a ≤ f x ∧ f x ≤ b) : a ≤ L ∧ L ≤ b := by
  have hconst (r : ℝ) : IsLimitAlong E (fun _ => r) c r :=
    ⟨hf.1, fun ε hε => ⟨1, zero_lt_one, fun _ _ => by simpa using hε⟩⟩
  exact ⟨(hconst a).le hf (fun x => (hb x).1),
    hf.le (hconst b) (fun x => (hb x).2)⟩

/-- A real function squeezed between two functions with the same subset limit has that limit. -/
lemma squeeze {f g h : E → ℝ} {L : ℝ}
    (hf : IsLimitAlong E f c L) (hh : IsLimitAlong E h c L)
    (hfg : ∀ x, f x ≤ g x) (hgh : ∀ x, g x ≤ h x) : IsLimitAlong E g c L := by
  refine (isLimitAlong_iff_sequence E g c L).mpr ⟨hf.1, fun u hu => ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((isLimitAlong_iff_sequence E f c L).mp hf |>.2 u hu)
    ((isLimitAlong_iff_sequence E h c L).mp hh |>.2 u hu)
    (fun n => hfg (u n)) (fun n => hgh (u n))

/-- The sum of two real functions has the sum of their limits along a subset. -/
lemma add {f g : E → ℝ} {Lf Lg : ℝ}
    (hf : IsLimitAlong E f c Lf) (hg : IsLimitAlong E g c Lg) :
    IsLimitAlong E (fun x => f x + g x) c (Lf + Lg) := by
  refine (isLimitAlong_iff_sequence E _ c _).mpr ⟨hf.1, fun u hu => ?_⟩
  exact ((isLimitAlong_iff_sequence E f c Lf).mp hf |>.2 u hu).add
    ((isLimitAlong_iff_sequence E g c Lg).mp hg |>.2 u hu)

/-- The difference of two real functions has the difference of their limits along a subset. -/
lemma sub {f g : E → ℝ} {Lf Lg : ℝ}
    (hf : IsLimitAlong E f c Lf) (hg : IsLimitAlong E g c Lg) :
    IsLimitAlong E (fun x => f x - g x) c (Lf - Lg) := by
  refine (isLimitAlong_iff_sequence E _ c _).mpr ⟨hf.1, fun u hu => ?_⟩
  exact ((isLimitAlong_iff_sequence E f c Lf).mp hf |>.2 u hu).sub
    ((isLimitAlong_iff_sequence E g c Lg).mp hg |>.2 u hu)

/-- The product of two real functions has the product of their limits along a subset. -/
lemma mul {f g : E → ℝ} {Lf Lg : ℝ}
    (hf : IsLimitAlong E f c Lf) (hg : IsLimitAlong E g c Lg) :
    IsLimitAlong E (fun x => f x * g x) c (Lf * Lg) := by
  refine (isLimitAlong_iff_sequence E _ c _).mpr ⟨hf.1, fun u hu => ?_⟩
  exact ((isLimitAlong_iff_sequence E f c Lf).mp hf |>.2 u hu).mul
    ((isLimitAlong_iff_sequence E g c Lg).mp hg |>.2 u hu)

/-- The quotient of two real functions with nonzero denominator values and nonzero denominator limit has the quotient limit along the subset. -/
lemma div {f g : E → ℝ} {Lf Lg : ℝ}
    (hf : IsLimitAlong E f c Lf) (hg : IsLimitAlong E g c Lg)
    (_hg0 : ∀ x, g x ≠ 0) (hLg : Lg ≠ 0) :
    IsLimitAlong E (fun x => f x / g x) c (Lf / Lg) := by
  refine (isLimitAlong_iff_sequence E _ c _).mpr ⟨hf.1, fun u hu => ?_⟩
  exact ((isLimitAlong_iff_sequence E f c Lf).mp hf |>.2 u hu).div
    ((isLimitAlong_iff_sequence E g c Lg).mp hg |>.2 u hu) hLg

/-- Absolute value preserves real subset limits. -/
lemma abs {f : E → ℝ} {L : ℝ} (hf : IsLimitAlong E f c L) :
    IsLimitAlong E (fun x => |f x|) c |L| := by
  refine (isLimitAlong_iff_sequence E _ c _).mpr ⟨hf.1, fun u hu => ?_⟩
  exact ((isLimitAlong_iff_sequence E f c L).mp hf |>.2 u hu).abs

end IsLimitAlong

/-- Accumulation is invariant under agreement on a punctured open interval about the point. -/
lemma accPt_principal_iff_of_local_agree
    {S A : Set ℝ} {c α : ℝ}
    (hα : 0 < α)
    (hA : (A \ {c}) ∩ Set.Ioo (c - α) (c + α) =
          (S \ {c}) ∩ Set.Ioo (c - α) (c + α)) :
    AccPt c (𝓟 A) ↔ AccPt c (𝓟 S) := by
  rw [accPt_principal_iff_Ioo, accPt_principal_iff_Ioo]
  constructor
  · intro hA_cluster ε hε
    let δ := min ε α
    have hδ_pos : 0 < δ := lt_min hε hα
    have hδ_le : δ ≤ α := min_le_right ε α
    have ⟨x, hx⟩ := hA_cluster hδ_pos
    rcases hx with ⟨hxIooA, hx_ne⟩
    rcases hxIooA with ⟨hx_small, hxA⟩
    have hx_big : x ∈ Set.Ioo (c - α) (c + α) := by
      have hleft : c - α < x := lt_of_le_of_lt (sub_le_sub_left hδ_le c) hx_small.1
      have hright : x < c + α :=
        lt_of_lt_of_le hx_small.2 (by simpa [add_comm] using add_le_add_left hδ_le c)
      exact Set.mem_Ioo.2 ⟨hleft, hright⟩
    have hxA_big : x ∈ (A \ {c}) ∩ Set.Ioo (c - α) (c + α) := by
      exact ⟨⟨hxA, hx_ne⟩, hx_big⟩
    have hxS_big : x ∈ (S \ {c}) ∩ Set.Ioo (c - α) (c + α) := by
      rwa [hA] at hxA_big
    have hδ_le' : δ ≤ ε := min_le_left ε α
    have hIoo_small : x ∈ Set.Ioo (c - δ) (c + δ) := hx_small
    have ⟨hxS_diff, _⟩ := hxS_big
    have ⟨hS_mem, _⟩ := hxS_diff
    have hIoo_big : x ∈ Set.Ioo (c - ε) (c + ε) := by
      have hleft_big : c - ε < x := by
        have hneg : -ε ≤ -δ := neg_le_neg hδ_le'
        have hleft_le := add_le_add_left hneg c
        have hleft_le' : c - ε ≤ c - δ := by
          simpa [sub_eq_add_neg, add_comm] using hleft_le
        exact lt_of_le_of_lt hleft_le' hx_small.1
      have hright_big : x < c + ε :=
        lt_of_lt_of_le hx_small.2 (by simpa [add_comm] using add_le_add_left hδ_le' c)
      exact Set.mem_Ioo.2 ⟨hleft_big, hright_big⟩
    have hset : x ∈ (Set.Ioo (c - ε) (c + ε) ∩ S) \ {c} := by
      constructor
      · constructor
        · exact hIoo_big
        · exact hS_mem
      · exact hx_ne
    exact ⟨x, hset⟩
  · intro hS_cluster ε hε
    let δ := min ε α
    have hδ_pos : 0 < δ := lt_min hε hα
    have hδ_le : δ ≤ α := min_le_right ε α
    have ⟨x, hx⟩ := hS_cluster hδ_pos
    rcases hx with ⟨hxIooS, hx_ne⟩
    rcases hxIooS with ⟨hx_small, hxS⟩
    have hx_big : x ∈ Set.Ioo (c - α) (c + α) := by
      have hleft : c - α < x := lt_of_le_of_lt (sub_le_sub_left hδ_le c) hx_small.1
      have hright : x < c + α :=
        lt_of_lt_of_le hx_small.2 (by simpa [add_comm] using add_le_add_left hδ_le c)
      exact Set.mem_Ioo.2 ⟨hleft, hright⟩
    have hxS_big : x ∈ (S \ {c}) ∩ Set.Ioo (c - α) (c + α) := by
      exact ⟨⟨hxS, hx_ne⟩, hx_big⟩
    have hxA_big : x ∈ (A \ {c}) ∩ Set.Ioo (c - α) (c + α) := by
      rwa [Eq.symm hA] at hxS_big
    have hδ_le' : δ ≤ ε := min_le_left ε α
    have hIoo_small : x ∈ Set.Ioo (c - δ) (c + δ) := hx_small
    have ⟨hxA_diff, _⟩ := hxA_big
    have ⟨hA_mem, _⟩ := hxA_diff
    have hIoo_big : x ∈ Set.Ioo (c - ε) (c + ε) := by
      have hleft_big : c - ε < x := by
        have hneg : -ε ≤ -δ := neg_le_neg hδ_le'
        have hleft_le := add_le_add_left hneg c
        have hleft_le' : c - ε ≤ c - δ := by
          simpa [sub_eq_add_neg, add_comm] using hleft_le
        exact lt_of_le_of_lt hleft_le' hx_small.1
      have hright_big : x < c + ε :=
        lt_of_lt_of_le hx_small.2 (by simpa [add_comm] using add_le_add_left hδ_le' c)
      exact Set.mem_Ioo.2 ⟨hleft_big, hright_big⟩
    have hset : x ∈ (Set.Ioo (c - ε) (c + ε) ∩ A) \ {c} := by
      constructor
      · constructor
        · exact hIoo_big
        · exact hA_mem
      · exact hx_ne
    exact ⟨x, hset⟩

/-- The punctured epsilon-delta condition transfers between approach sets that
agree in an open interval about the center. -/
lemma limitWithin_imp_of_local_agree
    {S A : Set ℝ} {c α L : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α)
    (hA : (A \ {c}) ∩ Set.Ioo (c - α) (c + α) =
          (S \ {c}) ∩ Set.Ioo (c - α) (c + α))
    (hlim : ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ > 0,
          ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → |x - c| < δ → |f x - L| < ε) :
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ δ > 0,
        ∀ ⦃x : ℝ⦄, x ∈ A → x ≠ c → |x - c| < δ → |f x - L| < ε := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_cond⟩ := hlim hε
  let δ' := min δ α
  have hδ'_pos : 0 < δ' := lt_min hδ_pos hα
  have hδ'_α : δ' ≤ α := min_le_right _ _
  have hδ'_δ : δ' ≤ δ := min_le_left _ _
  refine ⟨δ', hδ'_pos, ?_⟩
  intro x hxA hx_ne hx_lt
  have hx_small : x ∈ Set.Ioo (c - δ') (c + δ') := by
    have habs := abs_lt.1 hx_lt
    have hleft_small : c - δ' < x := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
        using add_lt_add_right habs.1 c
    have hright_small : x < c + δ' := by
      simpa [add_comm, add_left_comm, add_assoc]
        using add_lt_add_right habs.2 c
    exact Set.mem_Ioo.2 ⟨hleft_small, hright_small⟩
  have hx_big : x ∈ Set.Ioo (c - α) (c + α) := by
    have ⟨hleft_small, hright_small⟩ := Set.mem_Ioo.1 hx_small
    have hleft : c - α < x :=
      lt_of_le_of_lt (sub_le_sub_left hδ'_α c) hleft_small
    have hright : x < c + α :=
      lt_of_lt_of_le hright_small
        (by simpa [add_comm, add_left_comm, add_assoc]
            using add_le_add_left hδ'_α c)
    exact Set.mem_Ioo.2 ⟨hleft, hright⟩
  have hxA_big : x ∈ (A \ {c}) ∩ Set.Ioo (c - α) (c + α) :=
    ⟨⟨hxA, hx_ne⟩, hx_big⟩
  have hxS_big : x ∈ (S \ {c}) ∩ Set.Ioo (c - α) (c + α) := by
    rwa [hA] at hxA_big
  have hxS_diff : x ∈ S \ {c} := hxS_big.1
  have hS_mem : x ∈ S := hxS_diff.1
  have hδ_lt : |x - c| < δ := lt_of_lt_of_le hx_lt hδ'_δ
  exact hδ_cond hS_mem hx_ne hδ_lt

/-- Nonvacuous punctured limits are invariant under agreement of the approach sets near the point. -/
lemma isLimitAlong_punctured_iff_of_local_agree
    {S A : Set ℝ} {c α L : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α)
    (hA : (A \ {c}) ∩ Set.Ioo (c - α) (c + α) =
          (S \ {c}) ∩ Set.Ioo (c - α) (c + α))
    (_ : AccPt c (𝓟 S)) :
    IsLimitAlong (S \ {c}) ((S \ {c}).domRestrict f) c L ↔ IsLimitAlong (A \ {c}) ((A \ {c}).domRestrict f) c L := by
  rw [isLimitAlong_punctured_iff_epsdelta, isLimitAlong_punctured_iff_epsdelta]
  have h_cluster :
      AccPt c (𝓟 S) ↔ AccPt c (𝓟 A) :=
    (accPt_principal_iff_of_local_agree hα hA).symm
  have h_tendsto :
      (∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ > 0,
          ∀ ⦃x : ℝ⦄, x ∈ S → x ≠ c → |x - c| < δ → |f x - L| < ε) ↔
        (∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ > 0,
          ∀ ⦃x : ℝ⦄, x ∈ A → x ≠ c → |x - c| < δ → |f x - L| < ε) := by
    constructor
    · exact limitWithin_imp_of_local_agree hα hA
    · exact limitWithin_imp_of_local_agree hα hA.symm
  exact and_congr h_cluster h_tendsto


/-- When both one-sided approach sets accumulate, a punctured limit is equivalent to the two one-sided limits. -/
lemma isLimitAlong_punctured_iff_left_right {S : Set ℝ} {c L : ℝ} {f : ℝ → ℝ}
    (hleft : AccPt c (𝓟 (S ∩ Set.Iio c)))
    (hright : AccPt c (𝓟 (S ∩ Set.Ioi c))) :
    AccPt c (𝓟 S) ∧
      (IsLimitAlong (S \ {c}) ((S \ {c}).domRestrict f) c L ↔
        IsLimitAlong (S ∩ Set.Iio c) ((S ∩ Set.Iio c).domRestrict f) c L ∧
        IsLimitAlong (S ∩ Set.Ioi c) ((S ∩ Set.Ioi c).domRestrict f) c L) := by
  have hl : c ∈ closure (S ∩ Set.Iio c) :=
    closure_mono Set.sdiff_subset ((accPt_principal_iff_mem_closure_diff _ _).mp hleft)
  have hr : c ∈ closure (S ∩ Set.Ioi c) :=
    closure_mono Set.sdiff_subset ((accPt_principal_iff_mem_closure_diff _ _).mp hright)
  have heq : S \ {c} = (S ∩ Set.Iio c) ∪ (S ∩ Set.Ioi c) := by
    ext x
    simp only [Set.mem_sdiff_singleton, Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · rintro ⟨hs, hn⟩
      exact (lt_or_gt_of_ne hn).elim (fun h => Or.inl ⟨hs, h⟩) (fun h => Or.inr ⟨hs, h⟩)
    · rintro (⟨hs, h⟩ | ⟨hs, h⟩)
      · exact ⟨hs, ne_of_lt h⟩
      · exact ⟨hs, ne_of_gt h⟩
  have hc : AccPt c (𝓟 S) := by
    rw [accPt_principal_iff_mem_closure_diff, heq, closure_union]
    exact Or.inl hl
  refine ⟨hc, ?_⟩
  rw [isLimitAlong_restrict_iff_tendsto, isLimitAlong_restrict_iff_tendsto,
    isLimitAlong_restrict_iff_tendsto, heq, nhdsWithin_union, tendsto_sup]
  simp only [closure_union, Set.mem_union, hl, hr, true_or, true_and]

end LimitAlongSet

end
