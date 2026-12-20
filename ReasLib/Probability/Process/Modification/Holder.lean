/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Modification.RightContinuity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Compatibility of Hölder modifications

Two versions with pathwise Hölder bounds of positive exponent agree
at every time on their common interval outside a single null set. For
a countable family of such versions, one measurable null set works
for all pairs on their respective overlaps.

Agreement of paths off a null set also preserves the event that a
fixed Hölder bound holds. On a bounded time set, pathwise Hölder
regularity gives a deterministic constant at any smaller or equal
exponent with probability arbitrarily close to one.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section Overlap

variable {E : Type*}

/-- Two finite-horizon versions of the same process agree almost surely on
their common interval. -/
private lemma aeEq_on_overlap_of_versions
    {X Y Z : NNReal → Ω → E} {S T : NNReal}
    (hXY : ∀ t : NNReal, t ≤ S → X t =ᵐ[μ] Y t)
    (hXZ : ∀ t : NNReal, t ≤ T → X t =ᵐ[μ] Z t) :
    ∀ t : NNReal, t ≤ min S T → Y t =ᵐ[μ] Z t := by
  intro t ht
  -- Proof comment: on the overlap `[0, min S T]`, both versions agree almost surely with the
  -- same original process `X`, so they agree almost surely with each other.
  filter_upwards [hXY t (le_trans ht (min_le_left _ _)), hXZ t (le_trans ht (min_le_right _ _))]
    with ω hY hZ
  exact hY.symm.trans hZ

variable [MetricSpace E]

/-- Hölder control on `[0,T] ⊆ ℝ≥0` induces a Hölder map on the
corresponding real interval after composing with `Real.toNNReal`. -/
private lemma holderWith_realSubtypeIcc_of_holderOnWith
    {T K γ : ℝ≥0} {f : NNReal → E}
    (h : HolderOnWith K γ f (Set.Icc (0 : NNReal) T)) :
    HolderWith K γ (fun t : Set.Icc (0 : ℝ) (T : ℝ) ↦ f t.1.toNNReal) := by
  intro s t
  have hs : s.1.toNNReal ∈ Set.Icc (0 : NNReal) T := by
    constructor
    · simp
    · simpa using Real.toNNReal_mono s.2.2
  have ht : t.1.toNNReal ∈ Set.Icc (0 : NNReal) T := by
    constructor
    · simp
    · simpa using Real.toNNReal_mono t.2.2
  have hdist :
      edist s.1.toNNReal t.1.toNNReal ≤ edist s t := by
    have hdist_real : dist s.1.toNNReal t.1.toNNReal ≤ dist s t := by
      change dist _ _ ≤ dist s.1 t.1
      simpa using Real.lipschitzWith_toNNReal.dist_le_mul s.1 t.1
    simpa [edist_dist] using ENNReal.ofReal_le_ofReal hdist_real
  calc
    edist (f s.1.toNNReal) (f t.1.toNNReal) ≤ K * edist s.1.toNNReal t.1.toNNReal ^ (γ : ℝ) :=
      h s.1.toNNReal hs t.1.toNNReal ht
    _ ≤ K * edist s t ^ (γ : ℝ) := by
      gcongr

/-- Pathwise Hölder control on `[0,T] ⊆ ℝ≥0` yields right continuity on
the corresponding real interval subtype after composing with `Real.toNNReal`. -/
private lemma continuousWithinAt_realSubtypeIcc_of_holderOnWith
    {T K γ : ℝ≥0} {f : NNReal → E}
    (hγ : 0 < γ)
    (h : HolderOnWith K γ f (Set.Icc (0 : NNReal) T))
    (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    ContinuousWithinAt (fun s : Set.Icc (0 : ℝ) (T : ℝ) ↦ f s.1.toNNReal) (Set.Ici t) t := by
  -- Proof comment: the composed map is globally Hölder on the real interval subtype, hence
  -- continuous and therefore continuous within every right-neighborhood.
  have hcont :
      Continuous (fun s : Set.Icc (0 : ℝ) (T : ℝ) ↦ f s.1.toNNReal) :=
    (holderWith_realSubtypeIcc_of_holderOnWith h).continuous hγ
  exact hcont.continuousAt.continuousWithinAt

/-- Two versions of the same process with pathwise Hölder bounds of positive exponent
on their respective horizons are indistinguishable on the common interval. -/
lemma indistinguishable_on_overlap_of_holderVersions
    {X Y Z : NNReal → Ω → E} {S T rY rZ : ℝ≥0}
    (hXY : ∀ t : NNReal, t ≤ S → X t =ᵐ[μ] Y t)
    (hXZ : ∀ t : NNReal, t ≤ T → X t =ᵐ[μ] Z t)
    (hrY : 0 < rY) (hrZ : 0 < rZ)
    (hY :
      ∀ ω : Ω, ∃ K : ℝ≥0,
        HolderOnWith K rY (fun t : NNReal ↦ Y t ω) (Set.Icc (0 : NNReal) S))
    (hZ :
      ∀ ω : Ω, ∃ K : ℝ≥0,
        HolderOnWith K rZ (fun t : NNReal ↦ Z t ω) (Set.Icc (0 : NNReal) T)) :
    AreIndistinguishable μ
      (fun t : Set.Icc (0 : NNReal) (min S T) ↦ Y t.1)
      (fun t : Set.Icc (0 : NNReal) (min S T) ↦ Z t.1) := by
  let Yoverlap : Set.Icc (0 : ℝ) ((min S T : NNReal) : ℝ) → Ω → E :=
    fun t ω ↦ Y t.1.toNNReal ω
  let Zoverlap : Set.Icc (0 : ℝ) ((min S T : NNReal) : ℝ) → Ω → E :=
    fun t ω ↦ Z t.1.toNNReal ω
  -- Proof comment: first identify the two versions almost surely at each overlap time, then apply
  -- right-continuous uniqueness using pathwise Hölder control on the overlap
  -- interval subtype.
  have hmod : AreModifications μ Yoverlap Zoverlap := by
    intro t
    have htle : (t : ℝ) ≤ ((min S T : NNReal) : ℝ) := t.2.2
    have ht : t.1.toNNReal ≤ min S T := by
      refine le_min ?_ ?_
      · have hts : (t : ℝ) ≤ (S : ℝ) := htle.trans (min_le_left _ _)
        simpa [Real.toNNReal_coe] using Real.toNNReal_mono hts
      · have htt : (t : ℝ) ≤ (T : ℝ) := htle.trans (min_le_right _ _)
        simpa [Real.toNNReal_coe] using Real.toNNReal_mono htt
    simpa [Yoverlap, Zoverlap] using
      aeEq_on_overlap_of_versions (μ := μ) hXY hXZ t.1.toNNReal ht
  have hYrc :
      ∀ᵐ ω ∂μ,
        ∀ t : Set.Icc (0 : ℝ) ((min S T : NNReal) : ℝ),
          ContinuousWithinAt
            (processPath Yoverlap ω)
            (Set.Ici t) t := by
    -- Proof comment: every path is Hölder on `[0,S]`, hence also on the smaller overlap interval.
    filter_upwards with ω
    intro t
    rcases hY ω with ⟨K, hK⟩
    have hKoverlap :
        HolderOnWith K rY (fun s : NNReal ↦ Y s ω) (Set.Icc (0 : NNReal) (min S T)) :=
      hK.mono <| by
        intro s hs
        exact ⟨hs.1, le_trans hs.2 (min_le_left _ _)⟩
    exact
      continuousWithinAt_realSubtypeIcc_of_holderOnWith (T := min S T) hrY hKoverlap t
  have hZrc :
      ∀ᵐ ω ∂μ,
        ∀ t : Set.Icc (0 : ℝ) ((min S T : NNReal) : ℝ),
          ContinuousWithinAt
            (processPath Zoverlap ω)
            (Set.Ici t) t := by
    -- Proof comment: the same restriction argument applies to the `Z` version.
    filter_upwards with ω
    intro t
    rcases hZ ω with ⟨K, hK⟩
    have hKoverlap :
        HolderOnWith K rZ (fun s : NNReal ↦ Z s ω) (Set.Icc (0 : NNReal) (min S T)) :=
      hK.mono <| by
        intro s hs
        exact ⟨hs.1, le_trans hs.2 (min_le_right _ _)⟩
    exact
      continuousWithinAt_realSubtypeIcc_of_holderOnWith (T := min S T) hrZ hKoverlap t
  obtain ⟨N, hNmeas, hNzero, hN⟩ :=
    indistinguishable_of_forall_aeEq_of_ordConnected_of_ae_rightContinuous
      μ Yoverlap Zoverlap hmod Set.ordConnected_Icc hYrc hZrc
  refine ⟨N, hNmeas, hNzero, ?_⟩
  intro t ω hne
  have ht : (t.1 : ℝ) ∈ Set.Icc (0 : ℝ) ((min S T : NNReal) : ℝ) := by
    refine ⟨t.1.2, ?_⟩
    exact_mod_cast t.2.2
  apply hN ⟨t.1, ht⟩
  simpa [Yoverlap, Zoverlap, Real.toNNReal_coe] using hne

/-- For a countable family of versions of one process with pathwise Hölder bounds of positive
exponent, all pairs agree at every common time outside one measurable null set. -/
lemma exists_nullSet_of_countable_holderVersions
    {ι : Type*} [Countable ι]
    {X : NNReal → Ω → E} {T : ι → NNReal} {r : ι → ℝ≥0}
    {Y : ι → NNReal → Ω → E}
    (hmod : ∀ i, ∀ t : NNReal, t ≤ T i → X t =ᵐ[μ] Y i t)
    (hr : ∀ i, 0 < r i)
    (hY :
      ∀ i, ∀ ω : Ω, ∃ K : ℝ≥0,
        HolderOnWith K (r i) (fun t : NNReal ↦ Y i t ω) (Set.Icc (0 : NNReal) (T i))) :
    ∃ N : Set Ω, MeasurableSet N ∧ μ N = 0 ∧
      ∀ ⦃ω : Ω⦄, ω ∉ N →
        ∀ i j : ι, ∀ t : NNReal, t ≤ min (T i) (T j) → Y i t ω = Y j t ω := by
  have hpair :
      ∀ i j : ι, ∃ Nij : Set Ω, MeasurableSet Nij ∧ μ Nij = 0 ∧
        ∀ ⦃ω : Ω⦄, ω ∉ Nij →
          ∀ t : NNReal, t ≤ min (T i) (T j) → Y i t ω = Y j t ω := by
    intro i j
    rcases
      indistinguishable_on_overlap_of_holderVersions
        (μ := μ)
        (X := X)
        (Y := Y i)
        (Z := Y j)
        (S := T i)
        (T := T j)
        (rY := r i)
        (rZ := r j)
        (hXY := hmod i)
        (hXZ := hmod j)
        (hrY := hr i)
        (hrZ := hr j)
        (hY := hY i)
        (hZ := hY j) with
      ⟨Nij, hNij_meas, hNij_zero, hNij_sub⟩
    refine ⟨Nij, hNij_meas, hNij_zero, ?_⟩
    intro ω hω t ht
    -- Proof comment: the overlap indistinguishability witness already controls every common time;
    -- outside its null set, the two versions therefore agree pointwise on the overlap interval.
    by_contra hneq
    exact hω <| hNij_sub ⟨t, bot_le, ht⟩ hneq
  let N : Set Ω := ⋃ ij : ι × ι, Classical.choose (hpair ij.1 ij.2)
  refine ⟨N, ?_, ?_, ?_⟩
  · -- Proof comment: the master bad set is a countable union of measurable pairwise overlap null
    -- sets, so it remains measurable.
    refine MeasurableSet.iUnion ?_
    intro ij
    exact (Classical.choose_spec (hpair ij.1 ij.2)).1
  · -- Proof comment: countability of the index family preserves nullity under the union.
    simpa [N] using
      measure_iUnion_null
        (μ := μ)
        (s := fun ij : ι × ι ↦ Classical.choose (hpair ij.1 ij.2))
        (fun ij ↦ (Classical.choose_spec (hpair ij.1 ij.2)).2.1)
  · intro ω hω i j t ht
    have hωpair : ω ∉ Classical.choose (hpair i j) := by
      intro hmem
      exact hω <| Set.mem_iUnion.2 ⟨(i, j), hmem⟩
    exact (Classical.choose_spec (hpair i j)).2.2 hωpair t ht

end Overlap

/-- If two processes agree on a time set outside a null set of samples, their events of
satisfying a given Hölder bound on that time set agree almost surely. -/
lemma holderEvent_aeEq_of_eqOn_offNull
    {I E : Type*} [PseudoEMetricSpace I] [PseudoEMetricSpace E]
    {Y Z : I → Ω → E} {s : Set I} {K γ : ℝ≥0} {N : Set Ω}
    (hN : μ N = 0)
    (hEq :
      ∀ ⦃ω : Ω⦄, ω ∉ N →
        Set.EqOn (fun t : I ↦ Y t ω) (fun t : I ↦ Z t ω) s) :
    {ω | HolderOnWith K γ (fun t : I ↦ Y t ω) s} =ᵐ[μ]
      {ω | HolderOnWith K γ (fun t : I ↦ Z t ω) s} := by
  -- Proof comment: outside the null exceptional set, the two path restrictions are identical on
  -- the time set, so the Hölder predicate is equivalent pointwise there.
  have hNae : ∀ᵐ ω ∂μ, ω ∉ N := by
    rw [ae_iff]
    simpa using hN
  filter_upwards [hNae] with ω hω
  have hωeq := hEq hω
  apply propext
  constructor
  · intro hHolder s hs t ht
    have hsEq : Y s ω = Z s ω := hωeq (x := s) hs
    have htEq : Y t ω = Z t ω := hωeq (x := t) ht
    simpa [hsEq, htEq] using hHolder s hs t ht
  · intro hHolder s hs t ht
    have hsEq : Y s ω = Z s ω := hωeq (x := s) hs
    have htEq : Y t ω = Z t ω := hωeq (x := t) ht
    simpa [hsEq, htEq] using hHolder s hs t ht

/-- On a bounded time set, if every sample path is `q`-Hölder, then for each
`γ ≤ q` and `ε > 0` there is a deterministic `γ`-Hölder constant that works
with probability at least `1 - ε`. -/
lemma exists_holderConstant_of_pathwise_holderOnWith
    [IsProbabilityMeasure μ]
    {I E : Type*} [PseudoMetricSpace I] [PseudoEMetricSpace E]
    {Y : I → Ω → E} {s : Set I} {q γ : ℝ≥0}
    (hs : Bornology.IsBounded s)
    (hγq : γ ≤ q)
    (hY :
      ∀ ω : Ω, ∃ K : ℝ≥0,
        HolderOnWith K q (fun t : I ↦ Y t ω) s)
    (ε : ℝ)
    (hε : 0 < ε) :
    ∃ K : ℝ≥0,
      ENNReal.ofReal (1 - ε) ≤
        μ {ω | HolderOnWith K γ (fun t : I ↦ Y t ω) s} := by
  let A : ℕ → Set Ω := fun n ↦
    {ω | HolderOnWith (n : ℝ≥0) γ (fun t : I ↦ Y t ω) s}
  have hAmono : Monotone A := by
    intro n m hnm ω hω
    exact (show HolderOnWith (n : ℝ≥0) γ (fun t : I ↦ Y t ω) s from hω).mono_const
      (by exact_mod_cast hnm)
  have hAuniv : (⋃ n, A n) = Set.univ := by
    ext ω
    constructor
    · intro _
      simp
    · intro _
      rcases hY ω with ⟨Kq, hKq⟩
      rcases
        HolderOnWith.exists_holderOnWith_of_le
          (f := fun t : I ↦ Y t ω)
          (r := q)
          (s := γ)
          (A := s)
          ⟨Kq, hKq⟩
          hγq
          hs with
        ⟨Kγ, hKγ⟩
      let n : ℕ := Nat.ceil (Kγ : ℝ)
      have hKγn : Kγ ≤ n := by
        exact_mod_cast Nat.le_ceil (Kγ : ℝ)
      refine Set.mem_iUnion.2 ⟨n, ?_⟩
      exact hKγ.mono_const hKγn
  have htarget_lt : ENNReal.ofReal (1 - ε) < ⨆ n, μ (A n) := by
    rw [← hAmono.measure_iUnion (μ := μ), hAuniv, measure_univ]
    by_cases hε1 : ε ≤ 1
    · rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by linarith)
    · have hneg : 1 - ε < 0 := by
        linarith
      simp [ENNReal.ofReal_eq_zero.2 hneg.le]
  rcases lt_iSup_iff.mp htarget_lt with ⟨n, hn⟩
  refine ⟨n, hn.le⟩

end ProbabilityTheory
