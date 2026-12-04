/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Ziyu Wang, Zaiwen Wen, Chenyi Li, Min Cui, Qiming Dai, Shu Miao, Yi Yuan
-/

module

public import ReasLib.Analysis.MetricSpace.Sequence
public import ReasLib.Analysis.MetricSpace.Axioms
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Compactness.Compact

/-!
# The discrete metric

The discrete metric has distance zero on equal points and one on distinct points.
Balls of radius one half are singletons, convergence to a point is eventual equality
to it, and Cauchy sequences are eventually constant. The space is complete and
bounded, and its compact subsets are exactly the finite ones. Every open cover of a
subset has the uniform radius one half for balls about its points.

## References

* Terence Tao, *Analysis II*, Chapters 1 and 2.
* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 7, Section 7.4.
-/

@[expose] public section

/-- The discrete distance is zero on equal points and one on distinct points. -/
noncomputable def discreteMetric {X : Type*} (a b : X) : ℝ :=
  @ite ℝ (a = b) (Classical.decEq (α := X) a b) 0 1

/-- The discrete distance vanishes on the diagonal. -/
lemma discreteMetric_self {X : Type*} (a : X) : discreteMetric a a = 0 := by
  simp [discreteMetric]

/-- The discrete distance between distinct points is one. -/
lemma discreteMetric_of_ne {X : Type*} {a b : X} (h : a ≠ b) : discreteMetric a b = 1 := by
  simp [discreteMetric, h]

/-- The discrete distance is at most one half exactly when the points are equal. -/
lemma discreteMetric_le_one_half_iff_eq {X : Type*} (a b : X) :
    discreteMetric (X := X) a b ≤ (1 / 2 : ℝ) ↔ a = b := by
  classical
  by_cases h : a = b
  · subst h
    simp [discreteMetric]
  · constructor
    · intro hle
      have hle' : (1 : ℝ) ≤ (1 / 2 : ℝ) := by
        simpa [discreteMetric, h] using hle
      have hlt : (1 / 2 : ℝ) < (1 : ℝ) := by
        nlinarith
      exact (False.elim ((not_le_of_gt hlt) hle'))
    · intro hEq
      exact (h hEq).elim

/-- Convergence for the discrete distance is equivalent to eventual equality beyond a threshold at least the starting index. -/
theorem discreteMetric_converges_iff_eventually_eq {X : Type*}
    (x : ℕ → X) (m : ℕ) (x0 : X) :
    SeqConvergesFromWith (discreteMetric (X := X)) x m x0 ↔
      ∃ N ≥ m, ∀ n ≥ N, x n = x0 := by
  constructor
  · intro hconv
    unfold SeqConvergesFromWith at hconv
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) := by
      nlinarith
    rcases hconv (1 / 2 : ℝ) hpos with ⟨N, hNm, hbound⟩
    refine ⟨N, hNm, ?_⟩
    intro n hn
    have hle : discreteMetric (X := X) (x n) x0 ≤ (1 / 2 : ℝ) := hbound n hn
    exact (discreteMetric_le_one_half_iff_eq (a := x n) (b := x0)).1 hle
  · intro h
    rcases h with ⟨N, hNm, hEq⟩
    unfold SeqConvergesFromWith
    intro ε hε
    refine ⟨N, hNm, ?_⟩
    intro n hn
    have hx : x n = x0 := hEq n hn
    have hle : (0 : ℝ) ≤ ε := le_of_lt hε
    simpa [discreteMetric, hx] using hle

/-- The discrete distance is given by the zero-or-one equality test. -/
lemma discreteMetric_apply {X : Type*} (a b : X) :
    discreteMetric a b = @ite ℝ (a = b) (Classical.decEq (α := X) a b) 0 1 := rfl

/-- The discrete distance is symmetric. -/
lemma discreteMetric_comm {X : Type*} (a b : X) :
    discreteMetric a b = discreteMetric b a := by
  classical
  by_cases h : a = b
  · subst h
    rfl
  · simp [discreteMetric, h, Ne.symm h]

/-- The discrete distance satisfies the triangle inequality. -/
lemma discreteMetric_triangle {X : Type*} (a b c : X) :
    discreteMetric a c ≤ discreteMetric a b + discreteMetric b c := by
  classical
  by_cases hab : a = b
  · subst hab
    simp [discreteMetric_self]
  · by_cases hbc : b = c
    · subst hbc
      simp [discreteMetric_self]
    · by_cases hac : a = c
      · subst hac
        simp [discreteMetric, hab, hbc]
      · simp [discreteMetric, hab, hbc, hac]

/-- The discrete distance vanishes exactly when its arguments are equal. -/
lemma discreteMetric_eq_zero_iff {X : Type*} (a b : X) :
    discreteMetric a b = 0 ↔ a = b := by
  classical
  by_cases h : a = b <;> simp [discreteMetric, h]

/-- The discrete distance is nonnegative. -/
lemma discreteMetric_nonneg {X : Type*} (a b : X) : 0 ≤ discreteMetric a b := by
  classical
  by_cases h : a = b <;> simp [discreteMetric, h]

/-- The discrete distance satisfies the four explicit metric laws. -/
lemma discreteMetric_metricAxioms (X : Type*) : MetricAxioms (discreteMetric (X := X)) where
  eq_zero_iff := discreteMetric_eq_zero_iff
  comm := discreteMetric_comm
  triangle := discreteMetric_triangle
  nonneg := discreteMetric_nonneg

/-- The zero-or-one distance defines a metric on any type. -/
@[implicit_reducible]
noncomputable def discreteMetricSpace (X : Type*) : MetricSpace X :=
  { dist := discreteMetric
    dist_self := discreteMetric_self
    dist_comm := discreteMetric_comm
    dist_triangle := discreteMetric_triangle
    eq_of_dist_eq_zero := (discreteMetric_eq_zero_iff _ _).mp }

/-- The distance of the discrete metric space is the zero-or-one discrete distance. -/
lemma discreteMetricSpace_dist {X : Type*} (a b : X) :
    @dist X (discreteMetricSpace X).toPseudoMetricSpace.toDist a b = discreteMetric a b := rfl

private theorem discrete_complete_bounded_not_compact (X : Type*) [MetricSpace X] [Infinite X]
    (hd : ∀ a b : X, dist a b = discreteMetric a b) :
    CompleteSpace X ∧ BoundedSpace X ∧ ¬ CompactSpace X := by
  have hcomplete : CompleteSpace X := by
    refine Metric.complete_of_cauchySeq_tendsto ?_
    intro u hu
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hu (1 / 2) (by norm_num)
    refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) ?_⟩
    intro n hn
    exact (discreteMetric_le_one_half_iff_eq _ _).mp
      (by simpa only [hd] using (hN n hn).le)
  have hbounded : BoundedSpace X := by
    refine Metric.boundedSpace_iff.mpr ⟨1, ?_⟩
    intro a b
    rw [hd]
    classical
    by_cases h : a = b <;> simp [discreteMetric, h]
  have hdiscrete : DiscreteTopology X := by
    refine DiscreteTopology.of_forall_le_dist (r := 1) zero_lt_one ?_
    intro a b hab
    rw [hd, discreteMetric_of_ne hab]
  refine ⟨hcomplete, hbounded, ?_⟩
  intro hc
  have hf : (Set.univ : Set X).Finite :=
    @IsCompact.finite_of_discrete X _ Set.univ hdiscrete hc.isCompact_univ
  exact Set.infinite_univ hf

/-- An infinite type with its zero-or-one metric is complete and bounded but not compact. -/
theorem discreteMetricSpace_complete_bounded_not_compact (X : Type*) [Infinite X] :
    @CompleteSpace X (discreteMetricSpace X).toPseudoMetricSpace.toUniformSpace ∧
      @BoundedSpace X (discreteMetricSpace X).toPseudoMetricSpace.toBornology ∧
      ¬ @CompactSpace X
        (discreteMetricSpace X).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
  @discrete_complete_bounded_not_compact X (discreteMetricSpace X) _
    (fun _ _ => rfl)

/-- The whole of an infinite discrete metric space is closed and bounded but not compact. -/
theorem discreteMetricSpace_closed_bounded_not_compact (X : Type*) [Infinite X] :
    @IsClosed X
        (discreteMetricSpace X).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace Set.univ ∧
      @Bornology.IsBounded X (discreteMetricSpace X).toPseudoMetricSpace.toBornology Set.univ ∧
      ¬ @IsCompact X
        (discreteMetricSpace X).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        Set.univ := by
  obtain ⟨_, hb, hnc⟩ := discreteMetricSpace_complete_bounded_not_compact X
  refine ⟨@isClosed_univ X
    (discreteMetricSpace X).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace,
    @BoundedSpace.bounded_univ X (discreteMetricSpace X).toPseudoMetricSpace.toBornology hb, ?_⟩
  intro hc
  exact hnc ((@isCompact_univ_iff X
    (discreteMetricSpace X).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace).mp hc)

section

universe u v

open Filter
open scoped Topology

variable {X : Type u} [PseudoMetricSpace X] [DecidableEq X]

/-- In a zero-or-one pseudometric, two points have distance less than one exactly when they are equal. -/
lemma discreteMetric_dist_lt_one_iff_eq
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1))
    {x y : X} :
    dist x y < 1 ↔ x = y := by
  classical
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hval : dist x y = 1 := by simpa [hxy] using hdiscrete x y
    constructor
    · intro hlt
      have : False := by linarith
      exact this.elim
    · intro hcontr
      exact (hxy hcontr).elim

/-- Every ball of positive radius at most one in a zero-or-one pseudometric is a singleton. -/
lemma discreteMetric_ball_eq_singleton
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1))
    (x : X) {r : ℝ}
    (hrpos : 0 < r) (hrle : r ≤ 1) :
    Metric.ball x r = ({x} : Set X) := by
  classical
  ext y
  constructor
  · intro hy
    have hy' : dist y x < 1 :=
      lt_of_lt_of_le (by simpa [Metric.mem_ball] using hy) hrle
    have hy_eq :
        y = x :=
      (discreteMetric_dist_lt_one_iff_eq (X := X) hdiscrete).1 hy'
    simp [hy_eq]
  · intro hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    have hpos : (0 : ℝ) < r := hrpos
    simpa [Metric.mem_ball] using hpos

/-- Every Cauchy sequence for a zero-or-one pseudometric is eventually constant. -/
lemma discreteMetric_cauchySeq_eventually_const
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1))
    (u : ℕ → X)
    (hu : CauchySeq u) :
    ∃ x0, u =ᶠ[atTop] fun _ => x0 := by
  classical
  rcases (Metric.cauchySeq_iff (u := u)).1 hu (1 / 2 : ℝ) (by norm_num) with
    ⟨M, hM⟩
  refine ⟨u M, ?_⟩
  refine (eventually_atTop.2 ⟨M, ?_⟩)
  intro n hn
  have hdist : dist (u n) (u M) < (1 / 2 : ℝ) := hM n hn M le_rfl
  have hlt : dist (u n) (u M) < 1 := lt_of_lt_of_le hdist (by norm_num)
  exact (discreteMetric_dist_lt_one_iff_eq (X := X) hdiscrete).1 hlt

/-- Every pseudometric space whose distance is zero on equal points and one on distinct points is complete. -/
theorem discreteMetric_complete
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1)) :
    CompleteSpace X := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto ?_
  intro u hC
  rcases
      discreteMetric_cauchySeq_eventually_const (X := X) hdiscrete u hC with
    ⟨x0, hx0⟩
  have hconst : Tendsto (fun _ : ℕ => x0) atTop (𝓝 x0) := tendsto_const_nhds
  have hlim :
      Tendsto u atTop (𝓝 x0) :=
    (tendsto_congr' (hx0.symm : (fun _ : ℕ => x0) =ᶠ[atTop] u)).mp hconst
  exact ⟨x0, hlim⟩

/-- Every subset of an infinite zero-or-one pseudometric space is closed and bounded. -/
theorem discreteMetric_closed_and_bounded
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1))
    (hXinf : Infinite X) (K : Set X) :
    IsClosed K ∧ Bornology.IsBounded K := by
  classical
  have hOpen : IsOpen K := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hxK
    have hsubset : Metric.ball x (1 / 2 : ℝ) ⊆ K := by
      intro y hy
      have hy' :
          y = x :=
        (discreteMetric_dist_lt_one_iff_eq (X := X) hdiscrete).1
          (lt_of_lt_of_le hy (by norm_num))
      simp [hy', hxK]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
    have hballmem : Metric.ball x (1 / 2 : ℝ) ∈ 𝓝 x :=
      Metric.ball_mem_nhds _ hpos
    exact mem_of_superset hballmem hsubset
  have hOpenCompl : IsOpen Kᶜ := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hxKc
    have hsubset : Metric.ball x (1 / 2 : ℝ) ⊆ Kᶜ := by
      intro y hy
      have hy' :
          y = x :=
        (discreteMetric_dist_lt_one_iff_eq (X := X) hdiscrete).1
          (lt_of_lt_of_le hy (by norm_num))
      have hxnot : x ∉ K := by simpa using hxKc
      have hynot : y ∉ K := by simpa [hy'] using hxnot
      simpa using hynot
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
    have hballmem : Metric.ball x (1 / 2 : ℝ) ∈ 𝓝 x :=
      Metric.ball_mem_nhds _ hpos
    exact mem_of_superset hballmem hsubset
  have hClosed : IsClosed K := by
    simpa using hOpenCompl.isClosed_compl
  let x0 : X := Classical.choice hXinf.nonempty
  have hsubset : K ⊆ Metric.closedBall x0 1 := by
    intro x hx
    have hle : dist x x0 ≤ 1 := by
      have h := hdiscrete x x0
      by_cases hxx0 : x = x0
      · subst hxx0
        have : dist x0 x0 = (0 : ℝ) := dist_self _
        linarith
      · have hval : dist x x0 = 1 := by simpa [hxx0] using h
        linarith
    simpa [Metric.mem_closedBall] using hle
  have hbounded :
      Bornology.IsBounded K :=
    (Metric.isBounded_iff_subset_closedBall (c := x0) (s := K)).2
      ⟨1, hsubset⟩
  exact ⟨hClosed, hbounded⟩

/-- A subset of a zero-or-one pseudometric space is compact exactly when it is finite. -/
theorem discreteMetric_compact_iff_finite
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1))
    (K : Set X) :
    IsCompact K ↔ Set.Finite K := by
  classical
  constructor
  · intro hK
    let U : K → Set X := fun k => ({(k : X)} : Set X)
    have hUopen : ∀ k : K, IsOpen (U k) := by
      intro k
      have hball :
          Metric.ball (k : X) (1 / 2 : ℝ) = ({(k : X)} : Set X) :=
        discreteMetric_ball_eq_singleton (X := X) hdiscrete (k : X)
          (by norm_num) (by norm_num)
      have hsingleton : IsOpen ({(k : X)} : Set X) :=
        hball ▸ (Metric.isOpen_ball :
          IsOpen (Metric.ball (k : X) (1 / 2 : ℝ)))
      simpa [U] using hsingleton
    have hcover : K ⊆ ⋃ k : K, U k := by
      intro x hx
      refine Set.mem_iUnion.2 ?_
      refine ⟨⟨x, hx⟩, ?_⟩
      simp [U]
    rcases hK.elim_finite_subcover (U := U) hUopen hcover with ⟨t, hsub⟩
    have hfinite_image :
        (Set.Finite (Subtype.val '' (t : Set K))) :=
      (t.finite_toSet.image Subtype.val)
    have hsubset : K ⊆ Subtype.val '' (t : Set K) := by
      intro x hx
      have hx' := hsub hx
      rcases Set.mem_iUnion.mp hx' with ⟨k, hk⟩
      rcases Set.mem_iUnion.mp hk with ⟨hkt, hxk⟩
      have hx_eq : x = k := by
        have : x ∈ ({(k : X)} : Set X) := hxk
        simpa using this
      have hk' : k ∈ (t : Set K) := by simpa using hkt
      refine hx_eq ▸ ?_
      exact Set.mem_image_of_mem Subtype.val hk'
    exact hfinite_image.subset hsubset
  · intro hfin
    simpa using hfin.isCompact

/-- Every open cover of any subset of a zero-or-one pseudometric space contains a ball of radius one half around each point of the subset. -/
theorem discreteMetric_lebesgue_covering
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1))
    (K : Set X)
    {I : Type v} (U : I → Set X) (hUopen : ∀ i, IsOpen (U i))
    (hcover : K ⊆ ⋃ i, U i) :
    ∀ x ∈ K, ∃ i : I, Metric.ball x (1 / 2 : ℝ) ⊆ U i := by
  classical
  intro x hxK
  have hxU : x ∈ ⋃ i, U i := hcover hxK
  rcases Set.mem_iUnion.mp hxU with ⟨i, hi⟩
  have hUi : IsOpen (U i) := hUopen i
  refine ⟨i, ?_⟩
  intro y hy
  have hy' :
      y = x :=
    (discreteMetric_dist_lt_one_iff_eq (X := X) hdiscrete).1
      (lt_of_lt_of_le hy (by norm_num))
  simpa [hy'] using hi


end

/-- In a metric space whose distance is the zero-or-one discrete distance, points of a subtype at distance less than one half are equal. -/
lemma Subtype.eq_of_dist_lt_discrete_half {X : Type*} [MetricSpace X]
    (hdisc : ∀ x y : X, dist x y = discreteMetric (X := X) x y) {E : Set X}
    {x y : Subtype E} (hxy : dist x y < (1 / 2 : ℝ)) : x = y := by
  have hle : dist x y ≤ (1 / 2 : ℝ) := by
    exact le_of_lt hxy
  have hle' : dist (x : X) (y : X) ≤ (1 / 2 : ℝ) := by
    simpa [Subtype.dist_eq] using hle
  have hle'' : discreteMetric (X := X) (x : X) (y : X) ≤ (1 / 2 : ℝ) := by
    simpa [hdisc (x : X) (y : X)] using hle'
  have hEq : (x : X) = (y : X) :=
    (discreteMetric_le_one_half_iff_eq (a := (x : X)) (b := (y : X))).1 hle''
  apply Subtype.ext
  exact hEq

/-- In a metric space whose distance is the zero-or-one discrete distance, every singleton in every subspace is open. -/
lemma isOpen_singleton_subtype_of_discreteMetric {X : Type*} [MetricSpace X]
    (hdisc : ∀ x y : X, dist x y = discreteMetric (X := X) x y) {E : Set X}
    (x : Subtype E) : IsOpen ({x} : Set (Subtype E)) := by
  classical
  refine (Metric.isOpen_iff).2 ?_
  intro y hy
  have hyEq : y = x := by
    simpa using hy
  refine ⟨(1 / 2 : ℝ), ?_, ?_⟩
  · nlinarith
  · intro z hz
    have hz' : dist x z < (1 / 2 : ℝ) := by
      have hz1 : dist z y < (1 / 2 : ℝ) := (Metric.mem_ball).1 hz
      have hz2 : dist z x < (1 / 2 : ℝ) := by
        simpa [hyEq] using hz1
      have hz3 : dist x z < (1 / 2 : ℝ) := by
        simpa [dist_comm] using hz2
      exact hz3
    have hzx : z = x := by
      have hzx' : x = z :=
        Subtype.eq_of_dist_lt_discrete_half (hdisc := hdisc)
          (x := x) (y := z) hz'
      exact hzx'.symm
    simpa [hzx]

end
