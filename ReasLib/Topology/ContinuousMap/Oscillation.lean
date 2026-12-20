/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Oscillation of continuous paths on compact intervals

The oscillation of a real-valued path on `[0, N]` at mesh `δ` is the supremum
of its absolute increments between times at distance at most `δ`. The
supremum of these oscillations over a family gives a common modulus: if it
tends to zero as the positive mesh shrinks, the family is uniformly
equicontinuous on the interval.

A family contained in a compact set of paths has a vanishing modulus on
each such interval. The module also proves uniform equicontinuity of compact
families of continuous maps on compact subsets of the domain, using joint
continuity of evaluation in the compact-open topology.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology Uniformity

noncomputable section

namespace ContinuousMap

/-- The admissible oscillation values on `[0, N]` at mesh `δ`. -/
def compactIntervalOscillationValues (N : ℕ) (ω : C(NNReal, ℝ)) (δ : NNReal) : Set NNReal :=
  {r | ∃ s t : Set.Icc (0 : NNReal) N, dist (s : NNReal) t ≤ δ ∧ r = ‖ω s - ω t‖₊}

/-- The maximal oscillation of one path on `[0, N]` at mesh `δ`. -/
def compactIntervalOscillation (N : ℕ) (ω : C(NNReal, ℝ)) (δ : NNReal) : NNReal :=
  sSup (compactIntervalOscillationValues N ω δ)

/-- Every admissible pair contributes its oscillation value to the
compact-interval oscillation value set. -/
lemma mem_compactIntervalOscillationValues (N : ℕ) (ω : C(NNReal, ℝ)) (δ : NNReal)
    (s t : Set.Icc (0 : NNReal) N) (hst : dist (s : NNReal) t ≤ δ) :
    ‖ω s - ω t‖₊ ∈ compactIntervalOscillationValues N ω δ := by
  -- Proof comment: unfold the defining existential and package the chosen pair `(s, t)`.
  exact ⟨s, t, hst, rfl⟩

/-- The admissible oscillation values form a bounded-above set. -/
lemma bddAbove_compactIntervalOscillationValues (N : ℕ) (ω : C(NNReal, ℝ)) (δ : NNReal) :
    BddAbove (compactIntervalOscillationValues N ω δ) := by
  let admissiblePairs : Set (Set.Icc (0 : NNReal) N × Set.Icc (0 : NNReal) N) :=
    {p | dist (p.1 : NNReal) p.2 ≤ δ}
  let oscillationValue : Set.Icc (0 : NNReal) N × Set.Icc (0 : NNReal) N → NNReal :=
    fun p ↦ ‖ω p.1 - ω p.2‖₊
  have hClosedPairs : IsClosed admissiblePairs := by
    -- Proof comment: the mesh condition is the inverse image of the closed ray `(-∞, δ]`.
    have hDistCont :
        Continuous fun p : Set.Icc (0 : NNReal) N × Set.Icc (0 : NNReal) N ↦
          dist (p.1 : NNReal) p.2 :=
      continuous_fst.subtype_val.dist continuous_snd.subtype_val
    exact isClosed_le hDistCont continuous_const
  have hCompactPairs : IsCompact admissiblePairs := by
    -- Proof comment: the admissible-pair set is closed inside the compact square interval.
    simpa [admissiblePairs] using
      (isCompact_univ : IsCompact
        (Set.univ : Set (Set.Icc (0 : NNReal) N × Set.Icc (0 : NNReal) N))).inter_right
        hClosedPairs
  have hCompactImage : IsCompact (oscillationValue '' admissiblePairs) := by
    -- Proof comment: the oscillation value depends continuously on the chosen pair.
    exact hCompactPairs.image
      (((ω.continuous.comp continuous_fst.subtype_val).sub
        (ω.continuous.comp continuous_snd.subtype_val)).nnnorm)
  have hImageEq :
      oscillationValue '' admissiblePairs = compactIntervalOscillationValues N ω δ := by
    ext r
    constructor
    · rintro ⟨⟨s, t⟩, hp, rfl⟩
      exact ⟨s, t, hp, rfl⟩
    · rintro ⟨s, t, hst, rfl⟩
      exact ⟨⟨s, t⟩, hst, rfl⟩
  simpa [hImageEq] using hCompactImage.bddAbove

/-- The family supremum of compact-interval oscillations. -/
def compactIntervalOscillationSup (A : Set C(NNReal, ℝ)) (N : ℕ) (δ : NNReal) : ℝ≥0∞ :=
  ⨆ ω : A, ENNReal.ofReal (compactIntervalOscillation N ω.1 δ)

/-- Pointwise control on all admissible pairs bounds the corresponding
compact-interval oscillation. -/
lemma compactIntervalOscillation_le_of_forall (N : ℕ) (ω : C(NNReal, ℝ)) (δ η : NNReal)
    (hη : ∀ s t : Set.Icc (0 : NNReal) N, dist (s : NNReal) t ≤ δ → ‖ω s - ω t‖₊ ≤ η) :
    compactIntervalOscillation N ω δ ≤ η := by
  -- Proof comment: every admissible oscillation value is bounded by `η`, hence so is the supremum.
  refine csSup_le ?_ ?_
  · refine ⟨0, ?_⟩
    refine ⟨⟨0, by simp⟩, ⟨0, by simp⟩, by simp, by simp⟩
  · intro r hr
    rcases hr with ⟨s, t, hst, rfl⟩
    exact hη s t hst

/-- Each admissible increment on `[0, N]` is dominated by the maximal
oscillation at the same mesh. -/
lemma nnnorm_sub_le_compactIntervalOscillation (N : ℕ) (ω : C(NNReal, ℝ)) (δ : NNReal)
    (s t : Set.Icc (0 : NNReal) N) (hst : dist (s : NNReal) t ≤ δ) :
    ‖ω s - ω t‖₊ ≤ compactIntervalOscillation N ω δ := by
  -- Proof comment: the increment is one of the values entering the supremum.
  refine le_csSup (bddAbove_compactIntervalOscillationValues N ω δ) ?_
  exact mem_compactIntervalOscillationValues N ω δ s t hst

/-- A uniform pointwise oscillation bound on a family controls the family
supremum. -/
lemma compactIntervalOscillationSup_le_of_forall (A : Set C(NNReal, ℝ)) (N : ℕ) (δ η : NNReal)
    (hη : ∀ ω ∈ A, compactIntervalOscillation N ω δ ≤ η) :
    compactIntervalOscillationSup A N δ ≤ ENNReal.ofReal η := by
  -- Proof comment: bound each summand in the family `iSup` and then pass to the supremum.
  simpa [compactIntervalOscillationSup] using
    (iSup_le fun ω : A ↦ ENNReal.ofReal_le_ofReal (hη ω.1 ω.2))

/-- Decay of the family oscillation modulus on `[0, N]` yields uniform
equicontinuity on that compact interval. -/
lemma uniformEquicontinuousOnIcc_of_vanishing_oscillation
    (A : Set C(NNReal, ℝ)) (N : ℕ)
    (hA : Tendsto (fun δ : NNReal ↦ compactIntervalOscillationSup A N δ)
      (nhdsWithin (0 : NNReal) (Ioi 0)) (nhds (0 : ℝ≥0∞))) :
    UniformEquicontinuousOn ((↑) : A → NNReal → ℝ) (Set.Icc (0 : NNReal) N) := by
  -- Proof comment: rewrite to the metric `ε-δ` criterion on the interval restriction and use the
  -- oscillation supremum as the common modulus for all paths in `A`.
  rw [← uniformEquicontinuous_restrict_iff ((↑) : A → NNReal → ℝ)]
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  let η : NNReal := ⟨ε / 2, by positivity⟩
  have hηpos : 0 < η := by
    change 0 < ε / 2
    positivity
  have hηlt : (η : ℝ) < ε := by
    change ε / 2 < ε
    nlinarith
  have hSmall :
      {δ : NNReal | compactIntervalOscillationSup A N δ < ENNReal.ofReal η} ∈
        nhdsWithin (0 : NNReal) (Ioi 0) := by
    exact hA (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hηpos))
  rw [Metric.mem_nhdsWithin_iff] at hSmall
  rcases hSmall with ⟨δ₀, hδ₀pos, hδ₀small⟩
  refine ⟨δ₀, hδ₀pos, ?_⟩
  intro x y hxy i
  by_cases hxy0 : dist x y = 0
  · have hxyEq : x = y := dist_eq_zero.mp hxy0
    subst hxyEq
    simpa using hε
  · let δxy : NNReal := ⟨dist x y, dist_nonneg⟩
    have hδxy_mem : δxy ∈ Metric.ball (0 : NNReal) δ₀ ∩ Ioi (0 : NNReal) := by
      refine ⟨?_, ?_⟩
      · change dist δxy 0 < δ₀
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero]
        change |dist x y| < δ₀
        rwa [abs_of_nonneg dist_nonneg]
      · have hxyNe : x ≠ y := by
          simpa [dist_eq_zero] using hxy0
        have hxyPos : 0 < dist x y := dist_pos.mpr hxyNe
        exact hxyPos
    have hSupSmall : compactIntervalOscillationSup A N δxy < ENNReal.ofReal η :=
      hδ₀small hδxy_mem
    have hPathSmall :
        compactIntervalOscillation N i.1 δxy < η := by
      have hle :
          ENNReal.ofReal (compactIntervalOscillation N i.1 δxy) ≤
            compactIntervalOscillationSup A N δxy := by
        unfold compactIntervalOscillationSup
        exact le_iSup_of_le i le_rfl
      exact (ENNReal.ofReal_lt_ofReal_iff hηpos).mp (lt_of_le_of_lt hle hSupSmall)
    have hdist_le :
        ‖i.1 x - i.1 y‖₊ ≤ compactIntervalOscillation N i.1 δxy := by
      have hxy_le : dist (x : NNReal) y ≤ δxy := by
        change dist (x : NNReal) y ≤ dist x y
        exact le_rfl
      exact nnnorm_sub_le_compactIntervalOscillation N i.1 δxy x y hxy_le
    have hdist_lt : (‖i.1 x - i.1 y‖₊ : ℝ) < ε := by
      exact lt_trans (lt_of_le_of_lt hdist_le hPathSmall) hηlt
    simpa [Real.dist_eq] using hdist_lt

/-- On a compact set in the domain, a compact family of continuous maps is uniformly
equicontinuous. -/
theorem uniformEquicontinuousOn_of_isCompact {α β : Type*}
    [UniformSpace α] [UniformSpace β] [LocallyCompactPair α β]
    {K : Set C(α, β)} (hK : IsCompact K) {s : Set α} (hs : IsCompact s) :
    UniformEquicontinuousOn ((↑) : K → α → β) s := by
  have hEval : UniformContinuousOn (fun p : C(α, β) × α ↦ p.1 p.2) (K ×ˢ s) :=
    (hK.prod hs).uniformContinuousOn_of_continuous continuous_eval.continuousOn
  rw [((𝓤 α).basis_sets.inf_principal (s ×ˢ s)).uniformEquicontinuousOn_iff_left]
  intro W hW
  obtain ⟨U, hU, hClose⟩ :=
    ((𝓤 (C(α, β) × α)).basis_sets.uniformContinuousOn_iff (𝓤 β).basis_sets).mp hEval W hW
  obtain ⟨V, hV, T, hT, hVT⟩ := entourageProd_subset hU
  refine ⟨T, hT, ?_⟩
  intro x y hxy f
  -- The map coordinate stays fixed, so it lies on the diagonal of its entourage.
  exact hClose (f.1, x) ⟨f.2, hxy.2.1⟩ (f.1, y) ⟨f.2, hxy.2.2⟩
    (hVT ⟨refl_mem_uniformity hV, hxy.1⟩)

/-- A compact family of paths admits a uniform compact-interval
oscillation modulus on each fixed interval `[0, N]`. -/
lemma exists_oscillation_bound_of_isCompact (K : Set C(NNReal, ℝ)) (hK : IsCompact K) :
    ∀ N : ℕ, ∀ η : NNReal, 0 < η → ∃ δ : NNReal, 0 < δ ∧
      ∀ ω ∈ K, compactIntervalOscillation N ω δ ≤ η := by
  intro N η hη
  -- Joint evaluation on the compact product gives a common modulus for the interval.
  have hEq := uniformEquicontinuousOn_of_isCompact hK (isCompact_Icc (a := (0 : NNReal)) (b := N))
  rw [← uniformEquicontinuous_restrict_iff ((↑) : K → NNReal → ℝ),
    Metric.uniformEquicontinuous_iff] at hEq
  obtain ⟨r, hr, hclose⟩ := hEq η hη
  let δ : NNReal := ⟨r / 2, by positivity⟩
  have hδ : (δ : ℝ) < r := by
    change r / 2 < r
    linarith
  refine ⟨δ, by exact_mod_cast (half_pos hr), ?_⟩
  intro ω hω
  refine compactIntervalOscillation_le_of_forall N ω δ η fun s t hst ↦ ?_
  have hst' : dist s t < r := lt_of_le_of_lt hst hδ
  apply le_of_lt
  change (‖ω s - ω t‖₊ : ℝ) < (η : ℝ)
  rw [coe_nnnorm, Real.norm_eq_abs, ← Real.dist_eq]
  exact hclose s t hst' ⟨ω, hω⟩

/-- A compact ambient family gives a vanishing family oscillation
modulus on each fixed compact interval. -/
lemma tendsto_oscillationSup_of_subset_isCompact
    (K A : Set C(NNReal, ℝ)) (hK : IsCompact K) (hAK : A ⊆ K) (N : ℕ) :
    Tendsto (fun δ : NNReal ↦ compactIntervalOscillationSup A N δ)
      (nhdsWithin (0 : NNReal) (Ioi 0)) (nhds (0 : ℝ≥0∞)) := by
  -- Proof comment: use the metric neighborhood criterion at `0`, extracting one good positive mesh
  -- from the compact-family oscillation modulus on `K`.
  refine ENNReal.tendsto_nhds_zero.2 ?_
  intro ε hε
  by_cases hεTop : ε = ∞
  · simp [hεTop]
  · lift ε to NNReal using hεTop with η
    have hηpos : 0 < η := by
      exact_mod_cast hε
    obtain ⟨δ, hδPos, hδBound⟩ := exists_oscillation_bound_of_isCompact K hK N η hηpos
    have hSmall :
        {δ' : NNReal | compactIntervalOscillationSup A N δ' ≤ ENNReal.ofReal η} ∈
          nhdsWithin (0 : NNReal) (Ioi 0) := by
      rw [Metric.mem_nhdsWithin_iff]
      refine ⟨δ, hδPos, ?_⟩
      intro δ' hδ'
      refine compactIntervalOscillationSup_le_of_forall A N δ' η ?_
      intro ω hω
      have hδ'lt : δ' < δ := by
        simpa [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg δ'.2] using hδ'.1
      refine compactIntervalOscillation_le_of_forall N ω δ' η ?_
      intro s t hst
      have hst' : dist (s : NNReal) t ≤ δ := le_trans hst hδ'lt.le
      exact
        (nnnorm_sub_le_compactIntervalOscillation N ω δ s t hst').trans
          (hδBound ω (hAK hω))
    change {δ' : NNReal | compactIntervalOscillationSup A N δ' ≤ (η : ℝ≥0∞)} ∈ _
    simpa only [ENNReal.ofReal_coe_nnreal] using hSmall

end ContinuousMap
