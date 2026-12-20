/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.PNat.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Probability.Distributions.Uniform
public import ReasLib.Analysis.FunctionSymmetry.CoordinatePermutation
public import ReasLib.Combinatorics.Multinomial
public import ReasLib.Probability.PMF.Uniform
public import ReasLib.MeasureTheory.Measure.Measurability
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Empirical distributions of finite samples

The empirical distribution of a nonempty sample is the average of the Dirac
measures at its observations, counting repeated values with multiplicity.
It is invariant under coordinate permutations. On a measurable space whose
measurable sets separate points, it determines the tuple up to permutation,
so symmetric real-valued functions factor through the empirical distribution.

For words over a countable alphabet with measurable singletons, the module
describes events of prescribed empirical distribution by their symbol counts.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 12.
-/

set_option backward.isDefEq.respectTransparency false

public section

open MeasureTheory
open scoped BigOperators ENNReal

universe u v

variable {Ω : Type u} {E : Type v} [MeasurableSpace E]

/-- At each outcome, the empirical distribution of a finite family of observations is the
pushforward of the uniform law on its index set along the observed sample. -/
@[expose] noncomputable def empiricalDistribution (n : ℕ+) (X : Fin n → Ω → E) :
    Ω → ProbabilityMeasure E :=
  fun ω ↦
    ProbabilityMeasure.mapAEMeasurable
      ⟨(PMF.uniformOnFintype (Fin n)).toMeasure, inferInstance⟩
      ((Measurable.of_discrete : Measurable (fun i ↦ X i ω)).aemeasurable)

/-- The underlying measure of the empirical distribution is the average of the Dirac measures at
the sample values, with one term for each index. -/
theorem empiricalDistribution_toMeasure
    [MeasurableSpace Ω] (n : ℕ+) (X : Fin n → Ω → E) (ω : Ω) :
    (empiricalDistribution n X ω : Measure E) =
      (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (X i ω) := by
  classical
  ext s hs
  rw [empiricalDistribution, ProbabilityMeasure.toMeasure_map]
  have hX : Measurable (fun i ↦ X i ω) := Measurable.of_discrete
  rw [Measure.map_apply hX hs]
  change (PMF.uniformOnFintype (Fin n)).toMeasure ((fun i ↦ X i ω) ⁻¹' s) = _
  rw [PMF.toMeasure_apply _ (hX hs), tsum_fintype, Measure.smul_apply,
    Measure.finsetSum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : X i ω ∈ s
  · simp [Set.indicator_of_mem, Set.mem_preimage, hi, Measure.dirac_apply' _ hs]
  · simp [Set.indicator_of_notMem, Set.mem_preimage, hi, Measure.dirac_apply' _ hs]

/-- The empirical distribution of a deterministic finite tuple is obtained by treating its
entries as observations on the one-point outcome space. -/
@[expose] noncomputable def empiricalDistributionTuple {n : ℕ+} (x : Fin n → E) :
    ProbabilityMeasure E :=
  empiricalDistribution n (fun i (_ : Unit) ↦ x i) ()

variable {n : ℕ+}

/-- Reindexing a tuple by a permutation leaves its empirical distribution unchanged. -/
theorem empiricalDistributionTuple_comp_perm (ρ : Equiv.Perm (Fin n)) (x : Fin n → E) :
    empiricalDistributionTuple (x ∘ ρ) = empiricalDistributionTuple x := by
  apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
  intro s hs
  simp only [empiricalDistributionTuple, empiricalDistribution_toMeasure, Measure.smul_apply,
    hs, Function.comp_apply, Measure.finsetSum_apply, Measure.dirac_apply']
  congr 1
  exact Fintype.sum_bijective ρ ρ.bijective _ _ (fun i ↦ rfl)

/-- On a point-separating measurable space, two tuples of the same positive length with equal
empirical distributions differ by a coordinate permutation. -/
theorem exists_perm_of_eq_empiricalDistributionTuple [MeasurableSpace.SeparatesPoints E]
    {x y : Fin n → E} (hxy : empiricalDistributionTuple x = empiricalDistributionTuple y) :
    ∃ ρ : Equiv.Perm (Fin n), y = x ∘ ρ := by
  classical
  apply exists_perm_of_eq_fiber_card
  intro a
  let s : Set E := Set.range x ∪ Set.range y
  have hs : s.Finite := (Set.finite_range x).union (Set.finite_range y)
  have hsep (b : E) : ∃ t : Set E, MeasurableSet t ∧ a ∈ t ∧ (b ∈ t → b = a) := by
    by_cases hab : a = b
    · exact ⟨Set.univ, MeasurableSet.univ, Set.mem_univ _, fun _ ↦ hab.symm⟩
    · obtain ⟨t, ht, ha, hb⟩ := MeasurableSpace.exists_measurableSet_of_ne hab
      exact ⟨t, ht, ha, fun h ↦ (hb h).elim⟩
  choose t ht ha hb using hsep
  -- This measurable intersection isolates the value within the finite joint range.
  let u : Set E := ⋂ b ∈ s, t b
  have hu : MeasurableSet u := hs.measurableSet_biInter fun b _ ↦ ht b
  have hmem {b : E} (hbs : b ∈ s) : b ∈ u ↔ b = a := by
    simp only [u, Set.mem_iInter]
    exact ⟨fun h ↦ hb b (h b hbs), fun h c _ ↦ h.symm ▸ ha c⟩
  -- The mass of the intersection counts the coordinates of the isolated value.
  have hmass (w : Fin n → E) (hw : ∀ i, w i ∈ s) :
      (empiricalDistributionTuple w : Measure E) u =
        (n : ℝ≥0∞)⁻¹ * (Fintype.card {i // w i = a} : ℝ≥0∞) := by
    have hwmem (i : Fin n) : w i ∈ u ↔ w i = a := hmem (hw i)
    simp only [empiricalDistributionTuple, empiricalDistribution_toMeasure, Measure.smul_apply,
      Measure.finsetSum_apply, hu, smul_eq_mul, Measure.dirac_apply', Set.indicator,
      Pi.one_apply, hwmem, ← Finset.sum_filter]
    congr 1
    rw [Fintype.card_subtype]
    simp [nsmul_eq_mul]
  have heq := congrArg (fun μ : ProbabilityMeasure E ↦ (μ : Measure E) u) hxy
  change (empiricalDistributionTuple x : Measure E) u =
    (empiricalDistributionTuple y : Measure E) u at heq
  rw [hmass x (fun i ↦ Or.inl ⟨i, rfl⟩), hmass y (fun i ↦ Or.inr ⟨i, rfl⟩)] at heq
  have hcard := (ENNReal.mul_right_inj (a := (n : ℝ≥0∞)⁻¹) (by simp) (by simp)).mp heq
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact_mod_cast hcard

/-- On a point-separating measurable space, a symmetric real-valued function of a tuple of
positive length factors through its empirical distribution via a total function on probability
measures. -/
theorem IsSymmetricMap.exists_eq_comp_empiricalDistributionTuple
    [MeasurableSpace.SeparatesPoints E]
    (f : (Fin n → E) → ℝ) (hf : IsSymmetricMap f) :
    ∃ g : ProbabilityMeasure E → ℝ,
      f = fun x ↦ g (empiricalDistributionTuple (fun i ↦ x i)) := by
  have h : f.FactorsThrough empiricalDistributionTuple := by
    intro x y hxy
    obtain ⟨ρ, rfl⟩ := exists_perm_of_eq_empiricalDistributionTuple hxy
    exact (hf ρ x).symm
  exact ⟨Function.extend empiricalDistributionTuple f (fun _ ↦ 0),
    funext fun x ↦ (h.extend_apply (fun _ ↦ 0) x).symm⟩

namespace ProbabilityTheory

variable {S : Type u} [MeasurableSpace S]

/-- The empirical distribution of a word whose natural length is positive. -/
private noncomputable abbrev empiricalWordDistribution {n : ℕ} (hn : n ≠ 0) (x : Fin n → S) :
    ProbabilityMeasure S :=
  let x' : Fin (Nat.toPNat n (Nat.pos_of_ne_zero hn)) → S := x
  empiricalDistributionTuple x'

/-- The event that a word of length `n` has empirical law `ν`. It is empty for `n = 0`.
For positive length the event is the fiber of `empiricalDistributionTuple` at `ν`. -/
@[expose] noncomputable def empiricalDistributionEvent [MeasurableSingletonClass S]
    (n : ℕ) (ν : ProbabilityMeasure S) : Set (Fin n → S) :=
  if hn : n = 0 then ∅ else
    {x | empiricalDistributionTuple (n := Nat.toPNat n (Nat.pos_of_ne_zero hn)) x = ν}

/-- The deterministic empirical law of a word gives each singleton the
normalized coordinate count of that symbol. -/
theorem empiricalDistributionTuple_apply_singleton [DecidableEq S] [MeasurableSingletonClass S]
    {n : ℕ+} (x : Fin n → S) (a : S) :
    (empiricalDistributionTuple x : Measure S) {a} =
      ((empiricalCount (n : ℕ) x a : ℕ) : ENNReal) / ((n : ℕ) : ENNReal) := by
  have hCount :
      (∑ i : Fin n, (Measure.dirac (x i)) {a}) = empiricalCount (n : ℕ) x a := by
    -- Proof comment: the singleton mass of each Dirac term is the indicator of the equality
    -- `x i = a`, so the total sum is the cardinality of the matching fiber.
    simp only [Measure.dirac_apply, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply,
      Finset.sum_boole, empiricalCount, Fintype.card_subtype]
  have hMeasure :
      (empiricalDistributionTuple x : Measure S) =
        ((n : ℕ) : ENNReal)⁻¹ • ∑ i : Fin n, Measure.dirac (x i) := by
    -- Proof comment: specialize the owner formula for deterministic tuples to the current word.
    exact empiricalDistribution_toMeasure n (fun i (_ : Unit) ↦ x i) ()
  rw [hMeasure, Measure.smul_apply, Measure.finsetSum_apply]
  -- Proof comment: evaluating the finite sum of Dirac masses on `{a}` counts the matching
  -- coordinates exactly once.
  rw [hCount]
  simp [ENNReal.div_eq_inv_mul, smul_eq_mul]

/-- Membership in `empiricalDistributionEvent n ν` is the pointwise normalized-count condition when
`n ≠ 0`. -/
theorem mem_empiricalDistributionEvent_iff [DecidableEq S] [MeasurableSingletonClass S] [Countable S]
    {n : ℕ} {ν : ProbabilityMeasure S} {x : Fin n → S} :
    x ∈ empiricalDistributionEvent n ν ↔
      n ≠ 0 ∧
        ∀ a : S, (ν : Measure S) {a} = ((empiricalCount n x a : ℕ) : ENNReal) / (n : ENNReal) := by
  classical
  by_cases hn : n = 0
  · simp [empiricalDistributionEvent, hn]
  · constructor
    · intro hx
      have hx' : empiricalWordDistribution hn x = ν := by
        simpa only [empiricalDistributionEvent, dite_eq_right hn, Set.mem_ofPred_eq,
          empiricalWordDistribution] using hx
      refine ⟨hn, ?_⟩
      intro a
      -- Proof comment: compare the empirical law and `ν` on the singleton `{a}`.
      have hmass := empiricalDistributionTuple_apply_singleton
        (n := Nat.toPNat n (Nat.pos_of_ne_zero hn)) x a
      change (empiricalWordDistribution hn x : Measure S) {a} = _ at hmass
      rwa [hx'] at hmass
    · rintro ⟨hn0, hCount⟩
      have hPmf :
          ((ν : Measure S).toPMF) = ((empiricalWordDistribution hn0 x : Measure S).toPMF) := by
        ext a
        rw [Measure.toPMF_apply, Measure.toPMF_apply, hCount a]
        exact (empiricalDistributionTuple_apply_singleton
          (n := Nat.toPNat n (Nat.pos_of_ne_zero hn0)) x a).symm
      have hMeasure : (ν : Measure S) = (empiricalWordDistribution hn0 x : Measure S) := by
        -- Proof comment: on a singleton-measurable space, a probability measure is recovered from
        -- its point masses via `toPMF`.
        simpa [Measure.toPMF_toMeasure] using congrArg PMF.toMeasure hPmf
      have hx' : empiricalWordDistribution hn0 x = ν :=
        ProbabilityMeasure.toMeasure_injective hMeasure.symm
      simpa only [empiricalDistributionEvent, dite_eq_right hn0, Set.mem_ofPred_eq,
        empiricalWordDistribution] using hx'

/-- The set `E_n` of empirical distributions realized by words of length `n`. -/
@[expose] def empiricalDistributions [MeasurableSingletonClass S] (n : ℕ) : Set (ProbabilityMeasure S) :=
  fun ν ↦ ∃ x : Fin n → S, x ∈ empiricalDistributionEvent n ν

/-- A probability measure belongs to `empiricalDistributions n` exactly when it is realized
by some word of length `n`. -/
theorem mem_empiricalDistributions_iff [MeasurableSingletonClass S]
    (n : ℕ) (ν : ProbabilityMeasure S) :
    ν ∈ empiricalDistributions n ↔ ∃ x : Fin n → S, x ∈ empiricalDistributionEvent n ν := Iff.rfl

/-- Once one realizing word is fixed, the empirical-law event is exactly
the histogram level set determined by that word. -/
theorem empiricalDistributionEvent_eq_countLevelSet
    [DecidableEq S] [MeasurableSingletonClass S] [Countable S]
    {n : ℕ} {ν : ProbabilityMeasure S} {x : Fin n → S}
    (hx : x ∈ empiricalDistributionEvent n ν) :
    empiricalDistributionEvent n ν = {y : Fin n → S | empiricalCount n y = empiricalCount n x} := by
  ext y
  constructor
  · intro hy
    obtain ⟨hn, hyCount⟩ := mem_empiricalDistributionEvent_iff.mp hy
    obtain ⟨_, hxCount⟩ := mem_empiricalDistributionEvent_iff.mp hx
    ext a
    have hDiv :
        (((empiricalCount n y a : ℕ) : ENNReal) / (n : ENNReal)) =
          (((empiricalCount n x a : ℕ) : ENNReal) / (n : ENNReal)) := by
      rw [← hyCount a, ← hxCount a]
    have hnENN : (n : ENNReal) ≠ 0 := by
      exact_mod_cast hn
    have hMul := congrArg (fun t : ENNReal ↦ (n : ENNReal) * t) hDiv
    have hEqENN :
        (((empiricalCount n y a : ℕ) : ENNReal)) =
          (((empiricalCount n x a : ℕ) : ENNReal)) := by
      simpa [ENNReal.mul_div_cancel hnENN (ENNReal.natCast_ne_top n)] using hMul
    exact_mod_cast hEqENN
  · intro hy
    change empiricalCount n y = empiricalCount n x at hy
    obtain ⟨hn, hxCount⟩ := mem_empiricalDistributionEvent_iff.mp hx
    refine mem_empiricalDistributionEvent_iff.mpr ?_
    refine ⟨hn, ?_⟩
    intro a
    rw [hxCount a, congrArg (fun k : S → ℕ ↦ k a) hy]

end ProbabilityTheory

/-- The deterministic empirical distribution of the first `n` entries of a sequence, for
positive `n`, is unchanged by permuting those entries. -/
theorem empiricalDistribution_isNSymmetric (n : ℕ+) :
    IsNSymmetricSequenceMap (n : ℕ)
      (fun x : ℕ → E ↦ empiricalDistributionTuple (fun i : Fin n ↦ x i)) := by
  intro ρ x
  change empiricalDistributionTuple (fun i : Fin n ↦ permutePrefix (n : ℕ) ρ x i) =
    empiricalDistributionTuple (fun i : Fin n ↦ x i)
  rw [permutePrefix_restrict]
  exact empiricalDistributionTuple_comp_perm ρ (fun i : Fin n ↦ x i)
