/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.EmpiricalLaw
public import ReasLib.Probability.Entropy.Topology
public import ReasLib.Probability.EmpiricalType
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import ReasLib.MeasureTheory.Measure.Measurability
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sanov's theorem on a finite alphabet

The laws of the empirical measures of independent, identically distributed samples
on a finite discrete space satisfy a large-deviation upper bound on weakly closed
sets and a lower bound on weakly open sets. The rate at a probability measure is
its relative entropy with respect to the common sampling law. The speed is
`n + 1`, the number of samples in the empirical measure indexed by `n`.

The proof counts empirical types and approximates candidate laws by types
supported on the support of the sampling law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 23.
-/

public section

open Filter InformationTheory MeasureTheory
open scoped BigOperators Topology

noncomputable section

universe u v

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {S : Type v} [MeasurableSpace S]
variable [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S]

/-- For words of length `n + 1`, the empirical-distribution
event coincides with equality to the tuple-level empirical distribution. -/
private theorem mem_empiricalDistributionEvent_succ_iff [Fintype S] [DecidableEq S]
    {n : ℕ} {ν : ProbabilityMeasure S} {x : Fin (n + 1) → S} :
    x ∈ empiricalDistributionEvent (n + 1) ν ↔
      empiricalDistributionTuple (n := Nat.succPNat n) x = ν := by
  simp only [empiricalDistributionEvent, dite_eq_right (Nat.succ_ne_zero n), Set.mem_ofPred_eq]
  rfl


/-- Only finitely many empirical distributions are realized by words of length `n + 1`
on a finite alphabet, because their histogram coordinates have bounded counts. -/
private theorem finiteRealizedEmpiricalDistributions [Fintype S]
    (n : ℕ) :
    Finite {ν : ProbabilityMeasure S // ν ∈ empiricalDistributions (n + 1)} := by
  classical
  let witness : {ν : ProbabilityMeasure S // ν ∈ empiricalDistributions (n + 1)} → Fin (n + 1) → S :=
    fun ν ↦ Classical.choose ((mem_empiricalDistributions_iff (n + 1) ν.1).mp ν.2)
  let encodedCounts :
      {ν : ProbabilityMeasure S // ν ∈ empiricalDistributions (n + 1)} →
        {ℓ : Fin (Fintype.card S) → ℕ // ∑ i, ℓ i = n + 1} :=
    fun ν ↦
      ⟨fun i ↦ empiricalCount (n + 1) (witness ν) ((Fintype.equivFin S).symm i), by
        have hReindex :
            (∑ a : S, empiricalCount (n + 1) (witness ν) a) =
              ∑ i : Fin (Fintype.card S),
                empiricalCount (n + 1) (witness ν) ((Fintype.equivFin S).symm i) := by
          refine Fintype.sum_equiv (Fintype.equivFin S)
            (fun a : S ↦ empiricalCount (n + 1) (witness ν) a)
            (fun i : Fin (Fintype.card S) ↦
              empiricalCount (n + 1) (witness ν) ((Fintype.equivFin S).symm i)) ?_
          intro a
          simp
        calc
          ∑ i : Fin (Fintype.card S),
              empiricalCount (n + 1) (witness ν) ((Fintype.equivFin S).symm i)
              = ∑ a : S, empiricalCount (n + 1) (witness ν) a := by
                  simpa using hReindex.symm
          _ = n + 1 := sum_empiricalCount (n + 1) (witness ν)⟩
  have hInjective : Function.Injective encodedCounts := by
    intro ν₁ ν₂ hCounts
    apply Subtype.ext
    have hVal :
        (encodedCounts ν₁).1 = (encodedCounts ν₂).1 := congrArg Subtype.val hCounts
    have hx₁ :
        witness ν₁ ∈ empiricalDistributionEvent (n + 1) ν₁.1 :=
      Classical.choose_spec ((mem_empiricalDistributions_iff (n + 1) ν₁.1).mp ν₁.2)
    have hx₂ :
        witness ν₂ ∈ empiricalDistributionEvent (n + 1) ν₂.1 :=
      Classical.choose_spec ((mem_empiricalDistributions_iff (n + 1) ν₂.1).mp ν₂.2)
    have hTuple :
        empiricalDistributionTuple (n := Nat.succPNat n) (witness ν₁) =
          empiricalDistributionTuple (n := Nat.succPNat n) (witness ν₂) := by
      apply ProbabilityMeasure.toMeasure_injective
      have hPmf :
          (((empiricalDistributionTuple (n := Nat.succPNat n) (witness ν₁) :
              ProbabilityMeasure S) : Measure S).toPMF) =
            (((empiricalDistributionTuple (n := Nat.succPNat n) (witness ν₂) :
              ProbabilityMeasure S) : Measure S).toPMF) := by
        ext a
        have hCountEq :
            empiricalCount (n + 1) (witness ν₁) a = empiricalCount (n + 1) (witness ν₂) a := by
          have hCoord :=
            congrArg
              (fun k : Fin (Fintype.card S) → ℕ ↦ k (Fintype.equivFin S a))
              hVal
          simpa [encodedCounts, witness] using hCoord
        rw [Measure.toPMF_apply, Measure.toPMF_apply,
          empiricalDistributionTuple_apply_singleton (n := Nat.succPNat n) (witness ν₁) a,
          empiricalDistributionTuple_apply_singleton (n := Nat.succPNat n) (witness ν₂) a]
        change ((empiricalCount (n + 1) (witness ν₁) a : ℕ) : ENNReal) /
            ((n + 1 : ℕ) : ENNReal) =
          ((empiricalCount (n + 1) (witness ν₂) a : ℕ) : ENNReal) / ((n + 1 : ℕ) : ENNReal)
        rw [hCountEq]
      simpa [Measure.toPMF_toMeasure] using congrArg PMF.toMeasure hPmf
    calc
      ν₁.1 = empiricalDistributionTuple (n := Nat.succPNat n) (witness ν₁) := by
        simpa using (mem_empiricalDistributionEvent_succ_iff.mp hx₁).symm
      _ = empiricalDistributionTuple (n := Nat.succPNat n) (witness ν₂) := hTuple
      _ = ν₂.1 := mem_empiricalDistributionEvent_succ_iff.mp hx₂
  let histogramEmbedding :
      {ℓ : Fin (Fintype.card S) → ℕ // ∑ i, ℓ i = n + 1} →
        Fin (Fintype.card S) → Fin (n + 2) :=
    fun ℓ i ↦
      ⟨ℓ.1 i, by
        have hle : ℓ.1 i ≤ ∑ j : Fin (Fintype.card S), ℓ.1 j := by
          simpa using
            (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (by simp : i ∈ Finset.univ))
        exact Nat.lt_succ_iff.mpr (hle.trans (by simp [ℓ.2]))⟩
  have hHistogramEmbedding :
      Function.Injective histogramEmbedding := by
    intro ℓ₁ ℓ₂ hEq
    apply Subtype.ext
    funext i
    simpa [histogramEmbedding] using congrArg Fin.val (congrFun hEq i)
  -- Bounded histograms give a finite target without registering a temporary instance.
  exact Finite.of_injective (histogramEmbedding ∘ encodedCounts)
    (hHistogramEmbedding.comp hInjective)

/-- The number of empirical distributions realized by words of length
`n + 1` is bounded by the polynomial histogram count `(n + 2) ^ #S`. -/
private theorem empiricalDistributionsCard_le [Fintype S]
    (n : ℕ) :
    Nat.card {ν : ProbabilityMeasure S // ν ∈ empiricalDistributions (n + 1)} ≤
      (n + 2) ^ Fintype.card S := by
  classical
  let witness : {ν : ProbabilityMeasure S // ν ∈ empiricalDistributions (n + 1)} → Fin (n + 1) → S :=
    fun ν ↦ Classical.choose ((mem_empiricalDistributions_iff (n + 1) ν.1).mp ν.2)
  let encodedCounts :
      {ν : ProbabilityMeasure S // ν ∈ empiricalDistributions (n + 1)} →
        {ℓ : Fin (Fintype.card S) → ℕ // ∑ i, ℓ i = n + 1} :=
    fun ν ↦
      ⟨fun i ↦ empiricalCount (n + 1) (witness ν) ((Fintype.equivFin S).symm i), by
        have hReindex :
            (∑ a : S, empiricalCount (n + 1) (witness ν) a) =
              ∑ i : Fin (Fintype.card S),
                empiricalCount (n + 1) (witness ν) ((Fintype.equivFin S).symm i) := by
          refine Fintype.sum_equiv (Fintype.equivFin S)
            (fun a : S ↦ empiricalCount (n + 1) (witness ν) a)
            (fun i : Fin (Fintype.card S) ↦
              empiricalCount (n + 1) (witness ν) ((Fintype.equivFin S).symm i)) ?_
          intro a
          simp
        calc
          ∑ i : Fin (Fintype.card S),
              empiricalCount (n + 1) (witness ν) ((Fintype.equivFin S).symm i)
              = ∑ a : S, empiricalCount (n + 1) (witness ν) a := by
                  simpa using hReindex.symm
          _ = n + 1 := sum_empiricalCount (n + 1) (witness ν)⟩
  have hInjective : Function.Injective encodedCounts := by
    intro ν₁ ν₂ hCounts
    apply Subtype.ext
    have hVal :
        (encodedCounts ν₁).1 = (encodedCounts ν₂).1 := congrArg Subtype.val hCounts
    have hx₁ :
        witness ν₁ ∈ empiricalDistributionEvent (n + 1) ν₁.1 :=
      Classical.choose_spec ((mem_empiricalDistributions_iff (n + 1) ν₁.1).mp ν₁.2)
    have hx₂ :
        witness ν₂ ∈ empiricalDistributionEvent (n + 1) ν₂.1 :=
      Classical.choose_spec ((mem_empiricalDistributions_iff (n + 1) ν₂.1).mp ν₂.2)
    have hTuple :
        empiricalDistributionTuple (n := Nat.succPNat n) (witness ν₁) =
          empiricalDistributionTuple (n := Nat.succPNat n) (witness ν₂) := by
      apply ProbabilityMeasure.toMeasure_injective
      have hPmf :
          (((empiricalDistributionTuple (n := Nat.succPNat n) (witness ν₁) :
              ProbabilityMeasure S) : Measure S).toPMF) =
            (((empiricalDistributionTuple (n := Nat.succPNat n) (witness ν₂) :
              ProbabilityMeasure S) : Measure S).toPMF) := by
        ext a
        have hCountEq :
            empiricalCount (n + 1) (witness ν₁) a = empiricalCount (n + 1) (witness ν₂) a := by
          have hCoord :=
            congrArg
              (fun k : Fin (Fintype.card S) → ℕ ↦ k (Fintype.equivFin S a))
              hVal
          simpa [encodedCounts, witness] using hCoord
        rw [Measure.toPMF_apply, Measure.toPMF_apply,
          empiricalDistributionTuple_apply_singleton (n := Nat.succPNat n) (witness ν₁) a,
          empiricalDistributionTuple_apply_singleton (n := Nat.succPNat n) (witness ν₂) a]
        change ((empiricalCount (n + 1) (witness ν₁) a : ℕ) : ENNReal) /
            ((n + 1 : ℕ) : ENNReal) =
          ((empiricalCount (n + 1) (witness ν₂) a : ℕ) : ENNReal) / ((n + 1 : ℕ) : ENNReal)
        rw [hCountEq]
      simpa [Measure.toPMF_toMeasure] using congrArg PMF.toMeasure hPmf
    calc
      ν₁.1 = empiricalDistributionTuple (n := Nat.succPNat n) (witness ν₁) := by
        simpa using (mem_empiricalDistributionEvent_succ_iff.mp hx₁).symm
      _ = empiricalDistributionTuple (n := Nat.succPNat n) (witness ν₂) := hTuple
      _ = ν₂.1 := mem_empiricalDistributionEvent_succ_iff.mp hx₂
  let histogramEmbedding :
      {ℓ : Fin (Fintype.card S) → ℕ // ∑ i, ℓ i = n + 1} →
        Fin (Fintype.card S) → Fin (n + 2) :=
    fun ℓ i ↦
      ⟨ℓ.1 i, by
        have hle : ℓ.1 i ≤ ∑ j : Fin (Fintype.card S), ℓ.1 j := by
          simpa using
            (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (by simp : i ∈ Finset.univ))
        exact Nat.lt_succ_iff.mpr (hle.trans (by simp [ℓ.2]))⟩
  have hHistogramEmbedding :
      Function.Injective histogramEmbedding := by
    intro ℓ₁ ℓ₂ hEq
    apply Subtype.ext
    funext i
    simpa [histogramEmbedding] using congrArg Fin.val (congrFun hEq i)
  -- Encode directly into bounded count functions to avoid temporary instance registrations.
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
    Nat.card_le_card_of_injective (histogramEmbedding ∘ encodedCounts)
      (hHistogramEmbedding.comp hInjective)

/-- A single empirical distribution inside a measurable target set
already contributes to the empirical-measure law of that set. -/
private theorem empiricalDistributionProbability_le_empiricalMeasureLaw_of_mem
    [Fintype S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → S) (hX : ∀ n, Measurable (X n))
    (μ : ProbabilityMeasure S)
    (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hμ : ProbabilityMeasure.mapAEMeasurable ⟨P, inferInstance⟩ (hX 0).aemeasurable = μ)
    (s : Set (ProbabilityMeasure S)) (hs : MeasurableSet s)
    {ν : ProbabilityMeasure S} (hνs : ν ∈ s) (n : ℕ) :
    empiricalDistributionProbability μ (n + 1) ν ≤
      ((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s) := by
  classical
  let productLaw : Measure (Fin (n + 1) → S) :=
    ((ProbabilityMeasure.pi fun _ : Fin (n + 1) ↦ μ :
      ProbabilityMeasure (Fin (n + 1) → S)) : Measure (Fin (n + 1) → S))
  let targetSet : Set (Fin (n + 1) → S) :=
    {x : Fin (n + 1) → S | empiricalDistributionTuple (n := Nat.succPNat n) x ∈ s}
  have hEventSubset :
      empiricalDistributionEvent (n + 1) ν ⊆ targetSet := by
    intro x hx
    -- Proof comment: on the empirical-distribution event, the tuple empirical law is exactly `ν`,
    -- so membership of `ν` in `s` forces membership of the tuple in the target preimage.
    have hTuple : empiricalDistributionTuple (n := Nat.succPNat n) x = ν :=
      mem_empiricalDistributionEvent_succ_iff.mp hx
    simpa [targetSet, hTuple] using hνs
  -- Proof comment: compare the single empirical-distribution event with the full preimage of `s`
  -- under the tuple empirical-law map, then transport that preimage back to `empiricalMeasureLaw`.
  calc
    empiricalDistributionProbability μ (n + 1) ν
      = productLaw (empiricalDistributionEvent (n + 1) ν) := by
          rw [empiricalDistributionProbability_def]
    _ ≤ productLaw targetSet :=
          measure_mono hEventSubset
    _ = ((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s) := by
          symm
          exact empiricalMeasureLaw_apply_eq_productLaw_preimage
            (P := P) (X := X) (hX := hX) (μ := μ) hindep hident hμ s hs n

/-- On a finite discrete alphabet, vanishing on every `μ`-null
singleton is enough for absolute continuity with respect to `μ`. -/
private theorem absolutelyContinuous_of_nullSingletonImp
    [Fintype S]
    (μ ν : ProbabilityMeasure S)
    (hNull : ∀ a : S, (μ : Measure S) {a} = 0 → (ν : Measure S) {a} = 0) :
    (ν : Measure S) ≪ (μ : Measure S) := by
  by_contra hNotAc
  -- Proof comment: failure of absolute continuity is witnessed by a `μ`-null singleton carrying
  -- positive `ν`-mass, contradicting the singleton implication hypothesis.
  obtain ⟨a, hμa, hνa⟩ :=
    exists_singleton_mass_witness_of_not_absolutelyContinuous μ ν hNotAc
  exact hνa (hNull a hμa)

omit [MeasurableSpace S] [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S] in
/-- The polynomial histogram bound contributes a vanishing
`(n + 1)⁻¹ log` correction on the large-deviation scale. -/
private theorem scaledLogHistogramCardBound_tendsto_zero
    [Fintype S] :
    Tendsto
      (fun n : ℕ ↦
        ((n + 1 : ℝ) : EReal)⁻¹ *
          ENNReal.log ((((n + 2) ^ Fintype.card S : ℕ) : ENNReal)))
      atTop (𝓝 0) := by
  have hEq :
      (fun n : ℕ ↦
        ((n + 1 : ℝ) : EReal)⁻¹ *
          ENNReal.log ((((n + 2) ^ Fintype.card S : ℕ) : ENNReal))) =
        fun n : ℕ ↦
          (((Fintype.card S : ℝ) * Real.log (n + 2) / (n + 1) : ℝ) : EReal) := by
    funext n
    have hLog :
        ENNReal.log ((((n + 2) ^ Fintype.card S : ℕ) : ENNReal)) =
          (Real.log ((((n + 2) ^ Fintype.card S : ℕ) : ℝ)) : EReal) := by
      -- Proof comment: the histogram factor is a positive finite natural number, so its
      -- `ENNReal.log` is the ordinary real logarithm viewed inside `EReal`.
      exact ENNReal.log_pos_real (by simp) (by simp)
    calc
      ((n + 1 : ℝ) : EReal)⁻¹ * ENNReal.log ((((n + 2) ^ Fintype.card S : ℕ) : ENNReal))
          = ((n + 1 : ℝ) : EReal)⁻¹ *
              (Real.log ((((n + 2) ^ Fintype.card S : ℕ) : ℝ)) : EReal) := by
                rw [hLog]
      _ = ((Real.log ((((n + 2) ^ Fintype.card S : ℕ) : ℝ)) / (n + 1) : ℝ) : EReal) := by
            rw [mul_comm]
            rfl
      _ = (((Fintype.card S : ℝ) * Real.log (n + 2) / (n + 1) : ℝ) : EReal) := by
            congr 1
            rw [Nat.cast_pow, Real.log_pow]
            simp [Nat.cast_add, div_eq_mul_inv, mul_comm, mul_left_comm]
  have hLogDiv :
      Tendsto (fun n : ℕ ↦ Real.log (n + 2) / (n + 1 : ℝ)) atTop (𝓝 0) := by
    -- Proof comment: logarithmic growth is negligible compared with the linear scale `n + 1`,
    -- after shifting the standard real asymptotic theorem by `2`.
    convert
        (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop) using 1
    ext n
    rw [Function.comp, pow_one, one_mul]
    congr 1
    ring
  have hReal :
      Tendsto
        (fun n : ℕ ↦ (Fintype.card S : ℝ) * (Real.log (n + 2) / (n + 1 : ℝ)))
        atTop (𝓝 0) := by
    -- Proof comment: multiplying the vanishing logarithmic correction by the constant alphabet
    -- size still tends to `0`.
    simpa using hLogDiv.const_mul (Fintype.card S : ℝ)
  rw [hEq]
  exact
    (continuous_coe_real_ereal.tendsto 0).comp <| by
      simpa [mul_div_assoc] using hReal

/-- The closed-branch empirical-measure mass is controlled by the
finite family of realized empirical histograms. -/
private theorem empiricalMeasureLaw_apply_le_histogramUpper
    [Fintype S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → S) (hX : ∀ n, Measurable (X n))
    (μ : ProbabilityMeasure S)
    (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hμ : ProbabilityMeasure.mapAEMeasurable ⟨P, inferInstance⟩ (hX 0).aemeasurable = μ)
    (s : Set (ProbabilityMeasure S)) (hs : MeasurableSet s) (n : ℕ) :
    ((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s) ≤
      (((n + 2) ^ Fintype.card S : ℕ) : ENNReal) *
        EReal.exp (-((n + 1 : EReal) *
          sInf ((fun ν : ProbabilityMeasure S ↦
            (klDiv (ν : Measure S) (μ : Measure S) : EReal)) '' s))) := by
  classical
  let productLaw : Measure (Fin (n + 1) → S) :=
    ((ProbabilityMeasure.pi fun _ : Fin (n + 1) ↦ μ :
      ProbabilityMeasure (Fin (n + 1) → S)) : Measure (Fin (n + 1) → S))
  let targetSet : Set (Fin (n + 1) → S) :=
    {x : Fin (n + 1) → S | empiricalDistributionTuple (n := Nat.succPNat n) x ∈ s}
  have hFinite : (empiricalDistributions (S := S) (n + 1)).Finite :=
    finiteRealizedEmpiricalDistributions (S := S) n
  let laws : Finset (ProbabilityMeasure S) := hFinite.toFinset.filter (fun ν ↦ ν ∈ s)
  let bound : ENNReal := EReal.exp (-((n + 1 : EReal) *
    sInf ((fun ν : ProbabilityMeasure S ↦
      (klDiv (ν : Measure S) (μ : Measure S) : EReal)) '' s)))
  have hLaws (ν : ProbabilityMeasure S) :
      ν ∈ laws ↔ ν ∈ empiricalDistributions (n + 1) ∧ ν ∈ s := by
    simp only [laws, Finset.mem_filter, Set.Finite.mem_toFinset]
  have hTargetSet : targetSet = ⋃ ν ∈ laws, empiricalDistributionEvent (n + 1) ν := by
    ext x
    constructor
    · intro hx
      have hxemp : empiricalDistributionTuple (n := Nat.succPNat n) x ∈
          empiricalDistributions (n + 1) :=
        ⟨x, mem_empiricalDistributionEvent_succ_iff.mpr rfl⟩
      exact Set.mem_iUnion.2 ⟨_, Set.mem_iUnion.2
        ⟨(hLaws _).2 ⟨hxemp, hx⟩, mem_empiricalDistributionEvent_succ_iff.mpr rfl⟩⟩
    · intro hx
      rcases Set.mem_iUnion.1 hx with ⟨ν, hx⟩
      rcases Set.mem_iUnion.1 hx with ⟨hν, hxν⟩
      have hTuple := mem_empiricalDistributionEvent_succ_iff.mp hxν
      simpa only [targetSet, Set.mem_ofPred_eq, hTuple] using ((hLaws ν).1 hν).2
  have hTermBound (ν : ProbabilityMeasure S) (hν : ν ∈ laws) :
      productLaw (empiricalDistributionEvent (n + 1) ν) ≤ bound := by
    obtain ⟨hνemp, hνs⟩ := (hLaws ν).1 hν
    obtain ⟨_, hUpper⟩ :=
      empiricalDistributionProbability_bounds
        (μ := μ) (n := n + 1) (ν := ν) hνemp
    have hInf :
        sInf ((fun ρ : ProbabilityMeasure S ↦
            (klDiv (ρ : Measure S) (μ : Measure S) : EReal)) '' s) ≤
          (klDiv (ν : Measure S) (μ : Measure S) : EReal) := by
      exact sInf_le ⟨ν, hνs, rfl⟩
    have hMul :
        (n + 1 : EReal) *
            sInf ((fun ρ : ProbabilityMeasure S ↦
              (klDiv (ρ : Measure S) (μ : Measure S) : EReal)) '' s) ≤
          (n + 1 : EReal) * (klDiv (ν : Measure S) (μ : Measure S) : EReal) := by
      exact mul_le_mul_of_nonneg_left hInf (by exact_mod_cast Nat.zero_le (n + 1))
    have hExp :
        EReal.exp (-((n + 1 : EReal) * (klDiv (ν : Measure S) (μ : Measure S) : EReal))) ≤
          EReal.exp (-((n + 1 : EReal) *
            sInf ((fun ρ : ProbabilityMeasure S ↦
              (klDiv (ρ : Measure S) (μ : Measure S) : EReal)) '' s))) := by
      rw [EReal.exp_neg, EReal.exp_neg]
      exact ENNReal.inv_le_inv' (EReal.exp_monotone hMul)
    exact le_trans (by simpa [productLaw, empiricalDistributionProbability_def] using hUpper) hExp
  have hCardBound : laws.card ≤ (n + 2) ^ Fintype.card S := by
    calc
      laws.card ≤ hFinite.toFinset.card := Finset.card_filter_le _ _
      _ = Nat.card {ν : ProbabilityMeasure S // ν ∈ empiricalDistributions (n + 1)} := by
        exact (Set.ncard_eq_toFinset_card _ hFinite).symm
      _ ≤ (n + 2) ^ Fintype.card S := empiricalDistributionsCard_le n
  -- Sum the exact empirical-law events, then use the polynomial histogram count.
  calc
    ((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s)
        = productLaw targetSet :=
      empiricalMeasureLaw_apply_eq_productLaw_preimage
        (P := P) (X := X) (hX := hX) (μ := μ) hindep hident hμ s hs n
    _ ≤ ∑ ν ∈ laws, productLaw (empiricalDistributionEvent (n + 1) ν) := by
      rw [hTargetSet]
      exact measure_biUnion_finset_le laws _
    _ ≤ ∑ _ν ∈ laws, bound := Finset.sum_le_sum hTermBound
    _ = (laws.card : ENNReal) * bound := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((n + 2) ^ Fintype.card S : ℕ) : ENNReal) * bound := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCardBound) (zero_le : (0 : ENNReal) ≤ bound)


/-- After taking logarithms and dividing by `n + 1`, the histogram
upper bound splits into the vanishing polynomial correction and the rate term. -/
private theorem scaledLog_empiricalMeasureLaw_le_histogramUpper
    [Fintype S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → S) (hX : ∀ n, Measurable (X n))
    (μ : ProbabilityMeasure S)
    (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hμ : ProbabilityMeasure.mapAEMeasurable ⟨P, inferInstance⟩ (hX 0).aemeasurable = μ)
    (s : Set (ProbabilityMeasure S)) (hs : MeasurableSet s) (n : ℕ) :
    ((n + 1 : ℝ) : EReal)⁻¹ *
        (((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s).log) ≤
      (((n + 1 : ℝ) : EReal)⁻¹ *
          ENNReal.log ((((n + 2) ^ Fintype.card S : ℕ) : ENNReal))) +
        (-sInf ((fun ν : ProbabilityMeasure S ↦
          (klDiv (ν : Measure S) (μ : Measure S) : EReal)) '' s)) := by
  let rateInf : EReal :=
    sInf ((fun ν : ProbabilityMeasure S ↦
      (klDiv (ν : Measure S) (μ : Measure S) : EReal)) '' s)
  have hBound :=
    empiricalMeasureLaw_apply_le_histogramUpper
      (P := P) (X := X) (hX := hX) (μ := μ) hindep hident hμ s hs n
  have hLog :
      (((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s).log) ≤
        ENNReal.log
          ((((n + 2) ^ Fintype.card S : ℕ) : ENNReal) *
            EReal.exp (-((n + 1 : EReal) * rateInf))) := by
    -- Proof comment: `ENNReal.log` is monotone, so the histogram upper bound survives after
    -- taking logarithms.
    exact ENNReal.log_le_log hBound
  have hScaled :
      ((n + 1 : ℝ) : EReal)⁻¹ *
          (((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s).log) ≤
        ((n + 1 : ℝ) : EReal)⁻¹ *
          ENNReal.log
            ((((n + 2) ^ Fintype.card S : ℕ) : ENNReal) *
              EReal.exp (-((n + 1 : EReal) * rateInf))) := by
    -- Proof comment: multiplying by the positive factor `(n + 1)⁻¹` preserves the logarithmic
    -- inequality.
    exact mul_le_mul_of_nonneg_left hLog <| EReal.inv_nonneg_of_nonneg <| by positivity
  refine hScaled.trans_eq ?_
  have hCancelCast : (n + 1 : EReal) = ((n + 1 : ℝ) : EReal) := rfl
  have hDenom_pos : (0 : EReal) < ((n + 1 : ℝ) : EReal) := by
    exact_mod_cast (Nat.succ_pos n)
  have hDenom_bot : (((n + 1 : ℝ) : EReal)) ≠ ⊥ := by
    exact EReal.coe_ne_bot (n + 1 : ℝ)
  have hDenom_top : (((n + 1 : ℝ) : EReal)) ≠ ⊤ := by
    exact EReal.coe_ne_top (n + 1 : ℝ)
  have hDenom_zero : (((n + 1 : ℝ) : EReal)) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  have hInv_ne_top : (((n + 1 : ℝ) : EReal)⁻¹) ≠ ⊤ := (EReal.inv_lt_top _).ne
  -- Proof comment: `log (cardinality factor * exponential rate)` splits additively, and the
  -- factor `(n + 1)⁻¹` cancels against the exponential scale term.
  rw [ENNReal.log_mul_add, EReal.log_exp]
  rw [EReal.left_distrib_of_nonneg_of_ne_top
    (EReal.inv_nonneg_of_nonneg (by positivity)) hInv_ne_top]
  calc
    ((n + 1 : ℝ) : EReal)⁻¹ * ENNReal.log ((((n + 2) ^ Fintype.card S : ℕ) : ENNReal)) +
        ((n + 1 : ℝ) : EReal)⁻¹ * (-((n + 1 : EReal) * rateInf))
      = ((n + 1 : ℝ) : EReal)⁻¹ * ENNReal.log ((((n + 2) ^ Fintype.card S : ℕ) : ENNReal)) +
          ((((n + 1 : ℝ) : EReal)⁻¹ * (((n + 1 : ℝ) : EReal) * (-rateInf)))) := by
            rw [hCancelCast, neg_mul_eq_mul_neg]
    _ = ((n + 1 : ℝ) : EReal)⁻¹ * ENNReal.log ((((n + 2) ^ Fintype.card S : ℕ) : ENNReal)) +
          (-rateInf) := by
            congr 1
            calc
              ((n + 1 : ℝ) : EReal)⁻¹ * (((n + 1 : ℝ) : EReal) * (-rateInf))
                = ((((n + 1 : ℝ) : EReal) * (-rateInf)) / (((n + 1 : ℝ) : EReal))) := by
                    rw [← EReal.div_eq_inv_mul]
              _ = (((n + 1 : ℝ) : EReal) * (((-rateInf) / ((n + 1 : ℝ) : EReal)))) := by
                    rw [← EReal.mul_div]
              _ = -rateInf := by
                    rw [EReal.mul_div_cancel hDenom_bot hDenom_top hDenom_zero]
    _ =
        (((n + 1 : ℝ) : EReal)⁻¹ *
            ENNReal.log ((((n + 2) ^ Fintype.card S : ℕ) : ENNReal))) +
          (-sInf ((fun ν : ProbabilityMeasure S ↦
            (klDiv (ν : Measure S) (μ : Measure S) : EReal)) '' s)) := by
              simp [rateInf]

/-- On a finite alphabet, the real singleton masses of a probability
measure sum to `1`. -/
private theorem sum_singletonMassReal_eq_one
    [Fintype S] (ν : ProbabilityMeasure S) :
    ∑ a : S, (ν : Measure S).real {a} = 1 := by
  let f : BoundedContinuousFunction S ℝ := 1
  have hIntegral :
      ∫ x, f x ∂(ν : Measure S) = ∑ a : S, (ν : Measure S).real {a} * f a := by
    -- Proof comment: on a finite discrete alphabet, the integral of a bounded test function is
    -- the finite sum of the singleton masses weighted by the function values.
    simpa [smul_eq_mul] using
      (MeasureTheory.integral_fintype (μ := (ν : Measure S)) (f := fun x : S ↦ f x)
        (BoundedContinuousFunction.integrable (ν : Measure S) f))
  -- Proof comment: the constant-one test function integrates to the total mass `1`.
  calc
    ∑ a : S, (ν : Measure S).real {a}
      = ∑ a : S, (ν : Measure S).real {a} * f a := by simp [f]
    _ = ∫ x, f x ∂(ν : Measure S) := hIntegral.symm
    _ = 1 := by simp [f]

omit [MeasurableSpace S] [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S] in
/-- Every count vector on a finite alphabet with total mass `n + 1`
is realized by a word of length `n + 1`. -/
private theorem existsWordOfEmpiricalCounts
    [Fintype S] [DecidableEq S]
    (n : ℕ) (k : S → ℕ) (hk : ∑ a, k a = n + 1) :
    ∃ x : Fin (n + 1) → S, ∀ a : S, empiricalCount (n + 1) x a = k a := by
  classical
  let s : Sym S (n + 1) := (Sym.equivNatSumOfFintype S (n + 1)).symm ⟨k, hk⟩
  let v : List.Vector S (n + 1) :=
    ⟨(s : Multiset S).toList, by simp [Sym.card_coe]⟩
  refine ⟨v.get, ?_⟩
  intro a
  have hCount :
      empiricalCount (n + 1) v.get a = v.toList.count a := by
    -- Proof comment: rewrite the empirical count as the multiplicity of `a` in the canonical
    -- word list associated with the vector `v`.
    simpa [empiricalCount, Fintype.card_subtype] using
      Fin.card_filter_univ_eq_vector_get_eq_count a v
  -- Proof comment: the symmetric word attached to `k` has exactly the prescribed multiplicities.
  calc
    empiricalCount (n + 1) v.get a = v.toList.count a := hCount
    _ = (s : Multiset S).count a := by
          rw [show v.toList = (s : Multiset S).toList by rfl]
          rw [← Multiset.coe_count]
          exact congrArg (Multiset.count a) (Multiset.coe_toList (s : Multiset S))
    _ = k a := by
          simpa [s] using
            (Sym.coe_equivNatSumOfFintype_apply_apply (α := S) (n := n + 1) s a).symm

omit [MeasurableSpace S] [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S] in
/-- The logarithmic contribution of the Sanov lower prefactor vanishes
after scaling by `n + 1`. -/
private theorem scaledLogLowerPrefactor_tendsto_zero
    [Fintype S] :
    Tendsto
      (fun n : ℕ ↦
        ((n + 1 : ℝ) : EReal)⁻¹ *
          ENNReal.log (empiricalLowerPrefactor S (n + 1)))
      atTop (𝓝 0) := by
  have hEq :
      (fun n : ℕ ↦
        ((n + 1 : ℝ) : EReal)⁻¹ *
          ENNReal.log (empiricalLowerPrefactor S (n + 1))) =
        fun n : ℕ ↦
          -(((n + 1 : ℝ) : EReal)⁻¹ *
            ENNReal.log ((((n + 2) ^ Fintype.card S : ℕ) : ENNReal))) := by
    funext n
    have hPrefactor :
        empiricalLowerPrefactor S (n + 1) =
          ((((n + 2) ^ Fintype.card S : ℕ) : ENNReal)⁻¹) := by
      simp [empiricalLowerPrefactor, ENNReal.inv_pow, Nat.add_assoc]
    rw [hPrefactor, ENNReal.log_inv, mul_neg]
  -- Proof comment: the lower prefactor is the inverse polynomial factor from the upper bound, so
  -- its scaled logarithm is the negative of the already-controlled histogram correction.
  rw [hEq]
  simpa using (scaledLogHistogramCardBound_tendsto_zero (S := S)).neg

/-- Flooring `(n + 1) p` and dividing back by `n + 1` converges to
`p`. -/
private theorem floorRatio_floorMul_tendsto
    (p : ℝ) (hp : 0 ≤ p) :
    Tendsto
      (fun n : ℕ ↦ (Nat.floor (((n + 1 : ℕ) : ℝ) * p) : ℝ) / (n + 1))
      atTop (𝓝 p) := by
  -- Proof comment: this is the standard `⌊x p⌋ / x → p` limit, specialized to the shifted
  -- natural scale `x = n + 1`.
  have hShift :
      Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hLimit := (tendsto_nat_floor_mul_div_atTop hp).comp hShift
  change Tendsto (fun n : ℕ ↦ (Nat.floor (p * ((n : ℝ) + 1)) : ℝ) /
    ((n : ℝ) + 1)) atTop (𝓝 p) at hLimit
  simpa [Nat.cast_add, Nat.cast_one, mul_comm] using hLimit

/-- On the absolutely continuous face of the finite simplex, one can
round the singleton masses to integer counts of total mass `n + 1` while preserving every
`μ`-null coordinate. -/
private theorem roundedEmpiricalCountsOfAbsolutelyContinuousMeasure
    [Fintype S]
    (μ ν : ProbabilityMeasure S)
    (h_ac : (ν : Measure S) ≪ (μ : Measure S)) :
    ∃ k : ℕ → S → ℕ,
      (∀ n, ∑ a, k n a = n + 1) ∧
      (∀ a n, (μ : Measure S) {a} = 0 → k n a = 0) ∧
      (∀ a, Tendsto (fun n ↦ (k n a : ℝ) / (n + 1)) atTop
        (𝓝 ((ν : Measure S).real {a}))) := by
  classical
  let m : S → ℝ := fun a ↦ (ν : Measure S).real {a}
  have hm_nonneg : ∀ a : S, 0 ≤ m a := by
    intro a
    exact ENNReal.toReal_nonneg
  have hBaseExists : ∃ a0 : S, (μ : Measure S) {a0} ≠ 0 := by
    by_contra hBase
    have hZero : ∀ a : S, (μ : Measure S) {a} = 0 := by
      intro a
      by_contra hμa
      exact hBase ⟨a, hμa⟩
    have hSumZero : ∑ a : S, (μ : Measure S).real {a} = 0 := by
      simp [Measure.real, hZero]
    have hSumOne := sum_singletonMassReal_eq_one (S := S) μ
    linarith
  rcases hBaseExists with ⟨a0, hμa0⟩
  let offCount : ℕ → S → ℕ :=
    fun n a ↦ Nat.floor (((n + 1 : ℕ) : ℝ) * m a)
  let k : ℕ → S → ℕ :=
    fun n a ↦
      if a = a0 then
        (n + 1) - Finset.sum (Finset.univ.erase a0) (fun b ↦ offCount n b)
      else
        offCount n a
  have hMassOff_le_one :
      Finset.sum (Finset.univ.erase a0) m ≤ 1 := by
    have hSplit :
        m a0 + Finset.sum (Finset.univ.erase a0) m = 1 := by
      calc
        m a0 + Finset.sum (Finset.univ.erase a0) m = ∑ a : S, m a := by
          exact Finset.add_sum_erase (s := Finset.univ) (f := m) (Finset.mem_univ a0)
        _ = 1 := by
          simpa [m] using sum_singletonMassReal_eq_one (S := S) ν
    have hm_a0_nonneg : 0 ≤ m a0 := hm_nonneg a0
    linarith
  have hOffSum_le (n : ℕ) :
      Finset.sum (Finset.univ.erase a0) (offCount n) ≤ n + 1 := by
    have hReal :
        ((Finset.sum (Finset.univ.erase a0) (offCount n) : ℕ) : ℝ) ≤ n + 1 := by
      calc
        ((Finset.sum (Finset.univ.erase a0) (offCount n) : ℕ) : ℝ)
            = Finset.sum (Finset.univ.erase a0) (fun b ↦ (offCount n b : ℝ)) := by
                simp
        _ ≤ Finset.sum (Finset.univ.erase a0) (fun b ↦ (((n + 1 : ℕ) : ℝ) * m b)) := by
              refine Finset.sum_le_sum ?_
              intro b hb
              exact_mod_cast Nat.floor_le (mul_nonneg (by positivity) (hm_nonneg b))
        _ = ((n + 1 : ℕ) : ℝ) * Finset.sum (Finset.univ.erase a0) m := by
              rw [Finset.mul_sum]
        _ ≤ ((n + 1 : ℕ) : ℝ) * 1 := by
              gcongr
        _ = n + 1 := by
              norm_num
    exact_mod_cast hReal
  have hk_sum (n : ℕ) : ∑ a : S, k n a = n + 1 := by
    have hEraseEq :
        Finset.sum (Finset.univ.erase a0) (k n) =
          Finset.sum (Finset.univ.erase a0) (offCount n) := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      have ha0 : a ≠ a0 := by
        simpa using ha
      simp [k, offCount, ha0]
    have hDecomp :
        Finset.sum (Finset.univ.erase a0) (k n) + k n a0 = ∑ a : S, k n a := by
      exact Finset.sum_erase_add (s := Finset.univ) (a := a0) (f := k n) (by simp)
    calc
      ∑ a : S, k n a = Finset.sum (Finset.univ.erase a0) (k n) + k n a0 := hDecomp.symm
      _ = Finset.sum (Finset.univ.erase a0) (offCount n) + k n a0 := by
            rw [hEraseEq]
      _ = k n a0 + Finset.sum (Finset.univ.erase a0) (offCount n) := by
            rw [add_comm]
      _ = ((n + 1) - Finset.sum (Finset.univ.erase a0) (offCount n)) +
            Finset.sum (Finset.univ.erase a0) (offCount n) := by
              simp [k, offCount]
      _ = n + 1 := Nat.sub_add_cancel (hOffSum_le n)
  have hk_null (a : S) (n : ℕ) (hμa : (μ : Measure S) {a} = 0) :
      k n a = 0 := by
    by_cases ha0 : a = a0
    · exact False.elim (hμa0 (ha0 ▸ hμa))
    · have hνa : (ν : Measure S) {a} = 0 := h_ac hμa
      have hm_a : m a = 0 := by
        simp [m, Measure.real, hνa]
      simp [k, offCount, ha0, hm_a]
  have hk_off_tendsto {a : S} (ha : a ≠ a0) :
      Tendsto (fun n ↦ (k n a : ℝ) / (n + 1)) atTop (𝓝 (m a)) := by
    -- Proof comment: away from the distinguished coordinate, the counts are just the floored
    -- multiples of the target singleton mass.
    simpa [k, offCount, ha] using floorRatio_floorMul_tendsto (p := m a) (hm_nonneg a)
  have hk_base_eq (n : ℕ) :
      (k n a0 : ℝ) / (n + 1) =
        1 - Finset.sum (Finset.univ.erase a0) (fun b ↦ (k n b : ℝ) / (n + 1)) := by
    have hNat :
        k n a0 + Finset.sum (Finset.univ.erase a0) (k n) = n + 1 := by
      calc
        k n a0 + Finset.sum (Finset.univ.erase a0) (k n) = ∑ a : S, k n a := by
          simpa [add_comm] using
            (Finset.sum_erase_add (s := Finset.univ) (by simp) (f := k n))
        _ = n + 1 := hk_sum n
    have hReal :
        (k n a0 : ℝ) + Finset.sum (Finset.univ.erase a0) (fun b ↦ (k n b : ℝ)) = n + 1 := by
      exact_mod_cast hNat
    have hDenom : (n + 1 : ℝ) ≠ 0 := by positivity
    have hDiv :
        (k n a0 : ℝ) / (n + 1) +
            Finset.sum (Finset.univ.erase a0) (fun b ↦ (k n b : ℝ) / (n + 1)) =
          1 := by
      calc
        (k n a0 : ℝ) / (n + 1) +
            Finset.sum (Finset.univ.erase a0) (fun b ↦ (k n b : ℝ) / (n + 1))
            = (((k n a0 : ℝ) + Finset.sum (Finset.univ.erase a0) (fun b ↦ (k n b : ℝ))) /
                (n + 1)) := by
                  rw [add_div, Finset.sum_div]
        _ = (n + 1) / (n + 1 : ℝ) := by rw [hReal]
        _ = 1 := by field_simp [hDenom]
    linarith
  have hm_base_eq :
      m a0 = 1 - Finset.sum (Finset.univ.erase a0) m := by
    have hSplit :
        m a0 + Finset.sum (Finset.univ.erase a0) m = 1 := by
      calc
        m a0 + Finset.sum (Finset.univ.erase a0) m = ∑ a : S, m a := by
          exact Finset.add_sum_erase (s := Finset.univ) (f := m) (Finset.mem_univ a0)
        _ = 1 := by
          simpa [m] using sum_singletonMassReal_eq_one (S := S) ν
    linarith
  have hk_base_tendsto :
      Tendsto (fun n ↦ (k n a0 : ℝ) / (n + 1)) atTop (𝓝 (m a0)) := by
    have hOffSumTendsto :
        Tendsto
          (fun n ↦ Finset.sum (Finset.univ.erase a0) (fun b ↦ (k n b : ℝ) / (n + 1)))
          atTop
          (𝓝 (Finset.sum (Finset.univ.erase a0) m)) := by
      refine tendsto_finsetSum _ ?_
      intro b hb
      exact hk_off_tendsto (by simpa using hb)
    have hEq :
        (fun n ↦ (k n a0 : ℝ) / (n + 1)) =
          fun n ↦ 1 - Finset.sum (Finset.univ.erase a0) (fun b ↦ (k n b : ℝ) / (n + 1)) := by
      funext n
      exact hk_base_eq n
    rw [hEq, hm_base_eq]
    -- Proof comment: the distinguished coordinate is recovered from the simplex identity `sum = 1`
    -- after proving convergence of every other coordinate.
    exact tendsto_const_nhds.sub hOffSumTendsto
  refine ⟨k, hk_sum, ?_, ?_⟩
  · intro a n hμa
    exact hk_null a n hμa
  · intro a
    by_cases ha : a = a0
    · subst ha
      simpa [m] using hk_base_tendsto
    · simpa [m] using hk_off_tendsto ha

/-- The rounded count vectors can be realized by empirical
distributions that converge back to the absolutely continuous witness and preserve every
`μ`-null singleton. -/
private theorem empiricalApproximationOfAbsolutelyContinuousMeasure
    [Fintype S]
    (μ ν : ProbabilityMeasure S)
    (h_ac : (ν : Measure S) ≪ (μ : Measure S)) :
    ∃ νn : ℕ → ProbabilityMeasure S,
      (∀ n, νn n ∈ empiricalDistributions (n + 1)) ∧
      (∀ a, Tendsto (fun n ↦ (νn n : Measure S).real {a}) atTop
        (𝓝 ((ν : Measure S).real {a}))) ∧
      Tendsto νn atTop (𝓝 ν) ∧
      (∀ a n, (μ : Measure S) {a} = 0 → (νn n : Measure S) {a} = 0) := by
  classical
  obtain ⟨k, hkSum, hkNull, hkTendsto⟩ :=
    roundedEmpiricalCountsOfAbsolutelyContinuousMeasure (μ := μ) (ν := ν) h_ac
  let x : ∀ n : ℕ, Fin (n + 1) → S :=
    fun n ↦ Classical.choose (existsWordOfEmpiricalCounts (S := S) n (k n) (hkSum n))
  let νn : ℕ → ProbabilityMeasure S :=
    fun n ↦ empiricalDistributionTuple (n := Nat.succPNat n) (x n)
  have hxCount (n : ℕ) :
      ∀ a : S, empiricalCount (n + 1) (x n) a = k n a :=
    Classical.choose_spec (existsWordOfEmpiricalCounts (S := S) n (k n) (hkSum n))
  have hMassReal_eq (n : ℕ) (a : S) :
      (νn n : Measure S).real {a} = (k n a : ℝ) / (n + 1) := by
    -- Proof comment: the realized tuple has exactly the prescribed empirical counts, so the
    -- singleton masses are the normalized counts from the previous rounding step.
    dsimp [νn]
    rw [Measure.real, empiricalDistributionTuple_apply_singleton (n := Nat.succPNat n) (x := x n) a]
    change (((empiricalCount (n + 1) (x n) a : ℕ) : ENNReal) /
      ((n + 1 : ℕ) : ENNReal)).toReal = (k n a : ℝ) / (n + 1)
    rw [hxCount n a, ENNReal.toReal_div, ENNReal.toReal_natCast]
    congr 1
    simpa [Nat.cast_add, Nat.cast_one] using (ENNReal.toReal_natCast (n + 1))
  have hCoordReal (a : S) :
      Tendsto (fun n ↦ (νn n : Measure S).real {a}) atTop
        (𝓝 ((ν : Measure S).real {a})) := by
    have hEq :
        (fun n ↦ (νn n : Measure S).real {a}) =
          fun n ↦ (k n a : ℝ) / (n + 1) := by
      funext n
      exact hMassReal_eq n a
    rw [hEq]
    exact hkTendsto a
  refine ⟨νn, ?_, ?_, ?_, ?_⟩
  · intro n
    refine (mem_empiricalDistributions_iff (n + 1) (νn n)).2 ?_
    refine ⟨x n, ?_⟩
    exact mem_empiricalDistributionEvent_succ_iff.mpr rfl
  · intro a
    exact hCoordReal a
  · -- Proof comment: on a finite discrete alphabet, coordinatewise convergence of singleton
  -- masses is exactly weak convergence of probability measures.
    exact ProbabilityMeasure.tendsto_of_forall_real_singleton_tendsto hCoordReal
  · intro a n hμa
    dsimp [νn]
    rw [empiricalDistributionTuple_apply_singleton (n := Nat.succPNat n) (x := x n) a]
    change ((empiricalCount (n + 1) (x n) a : ℕ) : ENNReal) /
      ((n + 1 : ℕ) : ENNReal) = 0
    rw [hxCount n a, hkNull a n hμa]
    simp

/-- A single empirical witness inside an open target set gives a lower
bound on the scaled logarithmic empirical-measure mass. -/
private theorem scaledLog_empiricalMeasureLaw_ge_openWitness
    [Fintype S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → S) (hX : ∀ n, Measurable (X n))
    (μ : ProbabilityMeasure S)
    (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hμ : ProbabilityMeasure.mapAEMeasurable ⟨P, inferInstance⟩ (hX 0).aemeasurable = μ)
    (s : Set (ProbabilityMeasure S)) (hs : MeasurableSet s) (n : ℕ)
    {ν : ProbabilityMeasure S} (hνs : ν ∈ s) (hνemp : ν ∈ empiricalDistributions (n + 1))
    (_h_ac : (ν : Measure S) ≪ (μ : Measure S)) :
    (((n + 1 : ℝ) : EReal)⁻¹ * ENNReal.log (empiricalLowerPrefactor S (n + 1))) +
        (-(klDiv (ν : Measure S) (μ : Measure S) : EReal)) ≤
      ((n + 1 : ℝ) : EReal)⁻¹ *
        (((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s).log) := by
  let rate : ENNReal := klDiv (ν : Measure S) (μ : Measure S)
  have hEventLower :
      empiricalLowerPrefactor S (n + 1) * EReal.exp (-((n + 1 : EReal) * (rate : EReal))) ≤
        ((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s) := by
    obtain ⟨hLower, _⟩ :=
      empiricalDistributionProbability_bounds
        (μ := μ) (n := n + 1) (ν := ν) hνemp
    have hLowerRate :
        empiricalLowerPrefactor S (n + 1) * EReal.exp (-((n + 1 : EReal) * (rate : EReal))) ≤
          empiricalDistributionProbability μ (n + 1) ν := by
      simpa [rate] using hLower
    exact le_trans hLowerRate
      (empiricalDistributionProbability_le_empiricalMeasureLaw_of_mem
        (P := P) (X := X) (hX := hX) (μ := μ) hindep hident hμ s hs hνs n)
  have hLog :
      ENNReal.log
          (empiricalLowerPrefactor S (n + 1) *
            EReal.exp (-((n + 1 : EReal) * (rate : EReal)))) ≤
        (((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s).log) := by
    -- Proof comment: monotonicity of `ENNReal.log` transports the lower event-mass estimate to a
    -- logarithmic lower estimate.
    exact ENNReal.log_le_log hEventLower
  have hScaled :
      ((n + 1 : ℝ) : EReal)⁻¹ *
          ENNReal.log
            (empiricalLowerPrefactor S (n + 1) *
              EReal.exp (-((n + 1 : EReal) * (rate : EReal)))) ≤
        ((n + 1 : ℝ) : EReal)⁻¹ *
          (((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s).log) := by
    exact mul_le_mul_of_nonneg_left hLog <| EReal.inv_nonneg_of_nonneg <| by positivity
  have hCancelCast : (n + 1 : EReal) = ((n + 1 : ℝ) : EReal) := rfl
  have hDenom_bot : (((n + 1 : ℝ) : EReal)) ≠ ⊥ := by
    exact EReal.coe_ne_bot (n + 1 : ℝ)
  have hDenom_top : (((n + 1 : ℝ) : EReal)) ≠ ⊤ := by
    exact EReal.coe_ne_top (n + 1 : ℝ)
  have hDenom_zero : (((n + 1 : ℝ) : EReal)) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  have hInv_ne_top : (((n + 1 : ℝ) : EReal)⁻¹) ≠ ⊤ := (EReal.inv_lt_top _).ne
  have hLeft :
      ((n + 1 : ℝ) : EReal)⁻¹ *
          ENNReal.log
            (empiricalLowerPrefactor S (n + 1) *
              EReal.exp (-((n + 1 : EReal) * (rate : EReal)))) =
        (((n + 1 : ℝ) : EReal)⁻¹ * ENNReal.log (empiricalLowerPrefactor S (n + 1))) +
          (-(rate : EReal)) := by
  -- Proof comment: split the logarithm of the lower bound into the prefactor correction and the
  -- exponential KL term, then cancel the factor `(n + 1)⁻¹ * (n + 1)`.
    rw [ENNReal.log_mul_add, EReal.log_exp]
    rw [EReal.left_distrib_of_nonneg_of_ne_top
      (EReal.inv_nonneg_of_nonneg (by positivity)) hInv_ne_top]
    calc
      (((n + 1 : ℝ) : EReal)⁻¹ * ENNReal.log (empiricalLowerPrefactor S (n + 1))) +
          (((n + 1 : ℝ) : EReal)⁻¹ * (-((n + 1 : EReal) * (rate : EReal))))
        = (((n + 1 : ℝ) : EReal)⁻¹ * ENNReal.log (empiricalLowerPrefactor S (n + 1))) +
            ((((n + 1 : ℝ) : EReal)⁻¹ * (((n + 1 : ℝ) : EReal) * (-(rate : EReal))))) := by
              rw [hCancelCast, neg_mul_eq_mul_neg]
      _ = (((n + 1 : ℝ) : EReal)⁻¹ * ENNReal.log (empiricalLowerPrefactor S (n + 1))) +
            (-(rate : EReal)) := by
              congr 1
              calc
                ((n + 1 : ℝ) : EReal)⁻¹ * (((n + 1 : ℝ) : EReal) * (-(rate : EReal)))
                  = ((((n + 1 : ℝ) : EReal) * (-(rate : EReal))) /
                      (((n + 1 : ℝ) : EReal))) := by
                        rw [← EReal.div_eq_inv_mul]
                _ = (((n + 1 : ℝ) : EReal) * (((-(rate : EReal)) / ((n + 1 : ℝ) : EReal)))) := by
                      rw [← EReal.mul_div]
                _ = -(rate : EReal) := by
                      rw [EReal.mul_div_cancel hDenom_bot hDenom_top hDenom_zero]
  calc
    (((n + 1 : ℝ) : EReal)⁻¹ * ENNReal.log (empiricalLowerPrefactor S (n + 1))) +
        (-(rate : EReal))
      = ((n + 1 : ℝ) : EReal)⁻¹ *
          ENNReal.log
            (empiricalLowerPrefactor S (n + 1) *
              EReal.exp (-((n + 1 : EReal) * (rate : EReal)))) := hLeft.symm
    _ ≤ ((n + 1 : ℝ) : EReal)⁻¹ *
          (((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s).log) := hScaled

/-- Sanov's theorem. For i.i.d. `S`-valued random variables with common law `μ`, the
distributions of the empirical measures satisfy the large-deviation upper bound on closed sets and
the lower bound on open sets; in `0`-based indexing, the `n`th empirical measure
uses the first `n + 1` samples, so the speed is `n + 1`, and the rate function is the relative
entropy `ν ↦ klDiv (ν : Measure S) (μ : Measure S)`. -/
theorem sanov_empiricalMeasure_largeDeviations
    [Fintype S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → S) (hX : ∀ n, Measurable (X n))
    (μ : ProbabilityMeasure S)
    (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hμ : ProbabilityMeasure.mapAEMeasurable ⟨P, inferInstance⟩ (hX 0).aemeasurable = μ) :
    (∀ s : Set (ProbabilityMeasure S), IsClosed s →
      Filter.limsup
          (fun n : ℕ ↦
            ((n + 1 : ℝ) : EReal)⁻¹ *
              (((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s).log))
          atTop
        ≤ -sInf ((fun ν : ProbabilityMeasure S ↦
          (klDiv (ν : Measure S) (μ : Measure S) : EReal)) '' s)) ∧
      ∀ s : Set (ProbabilityMeasure S), IsOpen s →
        -sInf ((fun ν : ProbabilityMeasure S ↦
          (klDiv (ν : Measure S) (μ : Measure S) : EReal)) '' s) ≤
          Filter.liminf
            (fun n : ℕ ↦
              ((n + 1 : ℝ) : EReal)⁻¹ *
              (((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s).log))
            atTop := by
  constructor
  · intro s hsClosed
    let rateInf : EReal :=
      sInf ((fun ν : ProbabilityMeasure S ↦
        (klDiv (ν : Measure S) (μ : Measure S) : EReal)) '' s)
    let upperBound : ℕ → EReal :=
      fun n ↦
        (((n + 1 : ℝ) : EReal)⁻¹ *
            ENNReal.log ((((n + 2) ^ Fintype.card S : ℕ) : ENNReal))) +
          (-rateInf)
    have hPointwise :
        ∀ n : ℕ,
          ((n + 1 : ℝ) : EReal)⁻¹ *
              (((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s).log) ≤
            upperBound n := by
      intro n
      -- Proof comment: the closed-set branch uses the measurable-set fact `hsClosed.measurableSet`
      -- to feed the histogram upper bound into the scaled-log helper.
      simpa [upperBound, rateInf] using
        scaledLog_empiricalMeasureLaw_le_histogramUpper
          (P := P) (X := X) (hX := hX) (μ := μ) hindep hident hμ
          s (ProbabilityMeasure.measurableSet_of_isClosed_of_finite (S := S) hsClosed) n
    have hUpperTendsto : Tendsto upperBound atTop (𝓝 (-rateInf)) := by
      -- Proof comment: the polynomial histogram factor contributes the vanishing correction from
      -- `scaledLogHistogramCardBound_tendsto_zero`, so the whole upper envelope converges to the
      -- negative rate infimum.
      have hPair :
          Tendsto
            (fun n : ℕ ↦
              ((((n + 1 : ℝ) : EReal)⁻¹ *
                  ENNReal.log ((((n + 2) ^ Fintype.card S : ℕ) : ENNReal)),
                -rateInf)))
            atTop (𝓝 (0, -rateInf)) :=
        Filter.Tendsto.prodMk_nhds
          (scaledLogHistogramCardBound_tendsto_zero (S := S))
          tendsto_const_nhds
      have hAdd :=
        (EReal.continuousAt_add (p := (0, -rateInf)) (Or.inl (by simp)) (Or.inl (by simp))).tendsto
      have hSum := hAdd.comp hPair
      change Tendsto
        (fun n : ℕ ↦
          (((n + 1 : ℝ) : EReal)⁻¹ *
            ENNReal.log ((((n + 2) ^ Fintype.card S : ℕ) : ENNReal))) + (-rateInf))
        atTop (𝓝 (0 + -rateInf)) at hSum
      simpa [upperBound, rateInf] using hSum
    calc
      Filter.limsup
          (fun n : ℕ ↦
            ((n + 1 : ℝ) : EReal)⁻¹ *
              (((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s).log))
          atTop
        ≤ Filter.limsup upperBound atTop := by
            exact Filter.limsup_le_limsup (Eventually.of_forall hPointwise)
      _ = -rateInf := hUpperTendsto.limsup_eq
      _ = -sInf ((fun ν : ProbabilityMeasure S ↦
          (klDiv (ν : Measure S) (μ : Measure S) : EReal)) '' s) := by
            simp [rateInf]
  · intro s hsOpen
    by_cases hRateTop :
        sInf ((fun ν : ProbabilityMeasure S ↦
          (klDiv (ν : Measure S) (μ : Measure S) : EReal)) '' s) = ⊤
    · -- Proof comment: if the open-set rate infimum is `⊤`, then the lower bound is immediate
      -- because the left-hand side is `-⊤ = ⊥`.
      simpa [hRateTop] using
        (bot_le :
          (⊥ : EReal) ≤
            Filter.liminf
              (fun n : ℕ ↦
                ((n + 1 : ℝ) : EReal)⁻¹ *
                  (((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s).log))
              atTop)
    · -- Proof comment: the nontrivial open branch reduces to approximation. The
      -- support-preserving approximation step is provided by the empirical
      -- empirical approximation theorem, so the lower bound becomes a standard liminf witness
      -- argument.
      have hsMeasurable : MeasurableSet s := by
        have hComplMeas :
            MeasurableSet sᶜ :=
          ProbabilityMeasure.measurableSet_of_isClosed_of_finite (S := S) hsOpen.isClosed_compl
        simpa using hComplMeas.compl
      have hsNonempty : s.Nonempty := by
        by_cases hsEmpty : s = ∅
        · simp [hsEmpty] at hRateTop
        · exact Set.nonempty_iff_ne_empty.mpr hsEmpty
      rw [Filter.le_liminf_iff']
      intro y hy
      by_cases hyBot : y = ⊥
      · exact Filter.Eventually.of_forall fun n ↦ by simp [hyBot]
      have hImageNonempty :
          ((fun ν : ProbabilityMeasure S ↦
            (klDiv (ν : Measure S) (μ : Measure S) : EReal)) '' s).Nonempty :=
        hsNonempty.image fun ν : ProbabilityMeasure S ↦
          (klDiv (ν : Measure S) (μ : Measure S) : EReal)
      have hyInf :
          sInf ((fun ν : ProbabilityMeasure S ↦
            (klDiv (ν : Measure S) (μ : Measure S) : EReal)) '' s) < -y := by
        simpa using EReal.neg_strictAnti hy
      obtain ⟨z, hzInf, hzy⟩ := exists_between hyInf
      obtain ⟨ν, hνImage, hνz⟩ :=
        exists_lt_of_csInf_lt
          (s := (fun ν : ProbabilityMeasure S ↦
            (klDiv (ν : Measure S) (μ : Measure S) : EReal)) '' s)
          hImageNonempty hzInf
      rcases hνImage with ⟨ν, hνs, rfl⟩
      have hyRate :
          y < -((klDiv (ν : Measure S) (μ : Measure S) : EReal)) := by
        have hyz : y < -z := by
          simpa using EReal.neg_strictAnti hzy
        have hzν : -z < -((klDiv (ν : Measure S) (μ : Measure S) : EReal)) := by
          simpa using EReal.neg_strictAnti hνz
        exact hyz.trans hzν
      have hNegyTop : -y < ⊤ := by
        exact lt_top_iff_ne_top.mpr (by simpa using hyBot)
      have hzTop : z < ⊤ := hzy.trans hNegyTop
      have hRateTopWitness :
          ((klDiv (ν : Measure S) (μ : Measure S) : EReal)) ≠ ⊤ :=
        ne_top_of_lt (hνz.trans hzTop)
      have h_ac : (ν : Measure S) ≪ (μ : Measure S) := by
        by_contra hNotAc
        have hTop :
            (klDiv (ν : Measure S) (μ : Measure S) : EReal) = ⊤ := by
          rw [klDiv_eq_lintegral_klFun]
          simp [hNotAc]
        exact hRateTopWitness hTop
      obtain ⟨νn, hEmp, hCoord, hTendsto, hNull⟩ :=
        empiricalApproximationOfAbsolutelyContinuousMeasure (μ := μ) (ν := ν) h_ac
      have hEventuallyMem : ∀ᶠ n in atTop, νn n ∈ s :=
        hTendsto.eventually (hsOpen.mem_nhds hνs)
      have hAc_n : ∀ n, (νn n : Measure S) ≪ (μ : Measure S) := by
        intro n
        exact absolutelyContinuous_of_nullSingletonImp μ (νn n) (fun a hμa ↦ hNull a n hμa)
      have hKl :
          Tendsto
            (fun n ↦ klDiv (νn n : Measure S) (μ : Measure S))
            atTop
            (𝓝 (klDiv (ν : Measure S) (μ : Measure S))) :=
        klDiv_tendsto_of_singletonMassApproximation
          (μ := μ) (ν := ν) h_ac hAc_n hCoord
      have hKlEReal :
          Tendsto
            (fun n ↦ (klDiv (νn n : Measure S) (μ : Measure S) : EReal))
            atTop
            (𝓝 ((klDiv (ν : Measure S) (μ : Measure S) : EReal))) := by
        exact continuous_coe_ennreal_ereal.continuousAt.tendsto.comp hKl
      let lowerWitness : ℕ → EReal :=
        fun n ↦
          (((n + 1 : ℝ) : EReal)⁻¹ * ENNReal.log (empiricalLowerPrefactor S (n + 1))) +
            (-(klDiv (νn n : Measure S) (μ : Measure S) : EReal))
      have hEventuallyCompare :
          ∀ᶠ n in atTop,
            lowerWitness n ≤
              ((n + 1 : ℝ) : EReal)⁻¹ *
                (((empiricalMeasureLaw P X hX n : Measure (ProbabilityMeasure S)) s).log) := by
        filter_upwards [hEventuallyMem] with n hns
        simpa [lowerWitness] using
          scaledLog_empiricalMeasureLaw_ge_openWitness
            (P := P) (X := X) (hX := hX) (μ := μ) hindep hident hμ
            s hsMeasurable n hns (hEmp n) (hAc_n n)
      have hRateFinite : klDiv (ν : Measure S) (μ : Measure S) ≠ ⊤ := by
        simpa using hRateTopWitness
      have hNegKl :
          Tendsto
            (fun n ↦ -((klDiv (νn n : Measure S) (μ : Measure S) : EReal)))
            atTop
            (𝓝 (-((klDiv (ν : Measure S) (μ : Measure S) : EReal)))) := by
        exact continuous_neg.continuousAt.tendsto.comp hKlEReal
      have hLowerTendsto :
          Tendsto lowerWitness atTop (𝓝 (-((klDiv (ν : Measure S) (μ : Measure S) : EReal)))) := by
        have hPair :
            Tendsto
              (fun n : ℕ ↦
                ((((n + 1 : ℝ) : EReal)⁻¹ *
                    ENNReal.log (empiricalLowerPrefactor S (n + 1)),
                  -((klDiv (νn n : Measure S) (μ : Measure S) : EReal)))))
              atTop
              (𝓝 (0, -((klDiv (ν : Measure S) (μ : Measure S) : EReal)))) :=
          Filter.Tendsto.prodMk_nhds
            (scaledLogLowerPrefactor_tendsto_zero (S := S))
            hNegKl
        have hAdd :=
          (EReal.continuousAt_add
            (p := (0, -((klDiv (ν : Measure S) (μ : Measure S) : EReal))))
            (Or.inl (by simp))
            (Or.inl (by simpa using hRateFinite))).tendsto
        have hSum := hAdd.comp hPair
        change Tendsto
          (fun n : ℕ ↦
            (((n + 1 : ℝ) : EReal)⁻¹ *
              ENNReal.log (empiricalLowerPrefactor S (n + 1))) +
                -((klDiv (νn n : Measure S) (μ : Measure S) : EReal)))
          atTop (𝓝 (0 + -((klDiv (ν : Measure S) (μ : Measure S) : EReal)))) at hSum
        simpa [lowerWitness] using hSum
      have hyLower :
          y < Filter.liminf lowerWitness atTop := by
        rw [hLowerTendsto.liminf_eq]
        exact hyRate
      have hEventuallyLower : ∀ᶠ n in atTop, y < lowerWitness n :=
        eventually_lt_of_lt_liminf hyLower
      filter_upwards [hEventuallyLower, hEventuallyCompare] with n hyn hcomp
      exact hyn.le.trans hcomp

end ProbabilityTheory
