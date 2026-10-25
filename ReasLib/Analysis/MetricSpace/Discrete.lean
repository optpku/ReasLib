/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.Analysis.MetricSpace.Sequence
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Compactness.Compact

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

end
