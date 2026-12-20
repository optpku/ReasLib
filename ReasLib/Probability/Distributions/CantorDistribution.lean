/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.BinaryExpansion
public import ReasLib.MeasureTheory.Measure.Lebesgue.CantorSet
public import ReasLib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.Analysis.Real.Cardinality
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# The base-four Cantor distribution

Replace the binary digits of a uniform point on `[0, 1]` with the
corresponding base-four digits `0` and `3`, using the eventually-one
binary expansion at interior dyadic rationals. The resulting probability
law is also obtained from independent fair binary digits. Its cumulative
distribution function is continuous because the law has no atoms, and
the law is singular with respect to Lebesgue measure because it is
concentrated on the base-four Cantor set.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 7.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace Real

/-- A binary digit is turned into the corresponding base-four digit `0` or `3`. -/
private def duplicatedBaseFourDigit (b : Bool) : Fin 4 :=
  cond b 3 0

/-- The base-four expansion obtained by replacing binary digits with `0` and `3`. -/
private noncomputable def duplicatedBaseFourMap (ω : ℕ → Bool) : unitInterval :=
  ⟨Real.ofDigits fun n ↦ duplicatedBaseFourDigit (ω n),
    ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩⟩

/-- The textbook binary digits on `[0,1]`: at positive dyadic rationals below `1`, replace the
terminating-zero expansion `...1000` by the equivalent eventually-one expansion `...0111`. -/
private noncomputable def binaryDigitsEventuallyOne (x : unitInterval) : ℕ → Bool := by
  classical
  exact
    let ω := binaryDigits x
    if hω : ∃ N, 0 < N ∧ ω (N - 1) = true ∧ ∀ n ≥ N, ω n = false then
      let N := Nat.find hω
      fun n ↦ if n + 1 < N then ω n else if n + 1 = N then false else true
    else
      ω

/-- The map `F : [0,1] → [0,1]` obtained by duplicating the textbook
binary digits of `x` into base-four digits `0` and `3`, using the eventually-one expansion at
dyadic rationals below `1`. -/
noncomputable def dyadicDuplicationMap (x : unitInterval) : unitInterval :=
  duplicatedBaseFourMap (binaryDigitsEventuallyOne x)

/-- The measurable map obtained by duplicating the canonical binary
digits of a point of `[0,1]`. -/
private noncomputable def canonicalDyadicDuplicationMap (x : unitInterval) : unitInterval :=
  duplicatedBaseFourMap (binaryDigits x)

/-- The exceptional set where the textbook binary digits replace the
terminating-zero canonical expansion by the eventually-one expansion. -/
private def binaryDigitCorrectionSet : Set unitInterval :=
  {x | ∃ N, 0 < N ∧ binaryDigits x (N - 1) = true ∧
      ∀ n ≥ N, binaryDigits x n = false}

/-- The canonical duplicated-digit map is measurable because it is the
continuous `Real.ofDigits` construction applied to a measurable digit sequence. -/
private theorem measurable_canonicalDyadicDuplicationReal :
    Measurable (fun x : unitInterval ↦ (canonicalDyadicDuplicationMap x : ℝ)) := by
  -- Proof comment: first build the measurable base-four digit sequence, then compose with
  -- `Real.ofDigits`.
  change Measurable (fun x : unitInterval ↦
    Real.ofDigits fun n ↦ duplicatedBaseFourDigit (binaryDigits x n))
  refine Real.continuous_ofDigits.measurable.comp <| Measurable.of_eval fun n ↦ ?_
  exact (measurable_of_finite (duplicatedBaseFourDigit : Bool → Fin 4)).comp
    ((measurable_pi_apply n).comp measurable_binaryDigits)

/-- Replacing a terminating binary expansion `...1000` by the
equivalent eventually-one expansion `...0111` does not change the represented real number. -/
private theorem fromBinary_replace_eventuallyZero (ω : ℕ → Bool) (K : ℕ)
    (hK : ω K = true) (htail : ∀ n > K, ω n = false) :
    Real.fromBinary (fun n ↦ if n < K then ω n else if n = K then false else true) =
      Real.fromBinary ω := by
  let η : ℕ → Bool := fun n ↦ if n < K then ω n else if n = K then false else true
  -- Proof comment: compare the two binary expansions after splitting off the first `K` digits.
  have decode (a : ℕ → Bool) :
      (Real.fromBinary a : ℝ) = Real.ofDigits (fun n ↦ cond (a n) (1 : Fin 2) 0) := by
    change Real.ofDigits
      ((Homeomorph.piCongrRight fun _ ↦ finTwoEquiv.toHomeomorphOfDiscrete.symm) a) = _
    congr 1
  apply Subtype.ext
  change (Real.fromBinary η : ℝ) = (Real.fromBinary ω : ℝ)
  rw [decode η, decode ω]
  rw [Real.ofDigits_eq_sum_add_ofDigits (fun n ↦ cond (η n) (1 : Fin 2) 0) K,
    Real.ofDigits_eq_sum_add_ofDigits (fun n ↦ cond (ω n) (1 : Fin 2) 0) K]
  have hprefix :
      ∑ i ∈ Finset.range K, Real.ofDigitsTerm (fun n ↦ cond (η n) (1 : Fin 2) 0) i =
        ∑ i ∈ Finset.range K, Real.ofDigitsTerm (fun n ↦ cond (ω n) (1 : Fin 2) 0) i := by
    -- Proof comment: before the altered digit, the two binary strings are identical.
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' : i < K := Finset.mem_range.mp hi
    simp [Real.ofDigitsTerm, η, hi']
  rw [hprefix]
  have horigShape :
      (fun i ↦ cond (ω (i + K)) (1 : Fin 2) 0) = fun i ↦ if i = 0 then (1 : Fin 2) else 0 := by
    -- Proof comment: the original tail is `1000...`.
    funext i
    cases i with
    | zero =>
        simp [hK]
    | succ j =>
        have hfalse : ω (Nat.succ j + K) = false := by
          apply htail
          omega
        simp [hfalse]
  have hmodShape :
      (fun i ↦ cond (η (i + K)) (1 : Fin 2) 0) = fun i ↦ if i = 0 then (0 : Fin 2) else 1 := by
    -- Proof comment: the modified tail is `0111...`.
    funext i
    cases i with
    | zero =>
        simp [η]
    | succ j =>
      have hlt : ¬ Nat.succ j + K < K := by
        omega
      simp [η, hlt]
  have horigHalf :
      Real.ofDigits (fun i ↦ if i = 0 then (1 : Fin 2) else 0) = (1 : ℝ) / 2 := by
    -- Proof comment: `1000...` is the binary expansion of `1 / 2`.
    rw [Real.ofDigits_eq_sum_add_ofDigits (fun i ↦ if i = 0 then (1 : Fin 2) else 0) 1]
    simp [Real.ofDigits, Real.ofDigitsTerm]
  have hmodHalf :
      Real.ofDigits (fun i ↦ if i = 0 then (0 : Fin 2) else 1) = (1 : ℝ) / 2 := by
    -- Proof comment: `0111...` is the same number by `0.111... = 1`.
    have hones : Real.ofDigits (fun _ ↦ (1 : Fin 2)) = 1 := by
      exact Real.ofDigits_const_last_eq_one' (b := 2) (by norm_num)
    rw [Real.ofDigits_eq_sum_add_ofDigits (fun i ↦ if i = 0 then (0 : Fin 2) else 1) 1]
    simp [Real.ofDigitsTerm, hones]
  rw [hmodShape, horigShape, hmodHalf, horigHalf]

/-- The textbook binary digits still decode to the original point. -/
private theorem fromBinary_binaryDigitsEventuallyOne (x : unitInterval) :
    Real.fromBinary (binaryDigitsEventuallyOne x) = x := by
  classical
  -- First isolate the `...1000 = ...0111` replacement, then decode.
  by_cases hω : ∃ N, 0 < N ∧ binaryDigits x (N - 1) = true ∧
      ∀ n ≥ N, binaryDigits x n = false
  · let N := Nat.find hω
    have hN : 0 < N := (Nat.find_spec hω).1
    have hdigit : binaryDigits x (N - 1) = true := (Nat.find_spec hω).2.1
    have htail : ∀ n > N - 1, binaryDigits x n = false := by
      -- Proof comment: every digit strictly after the last `1` vanishes in the terminating tail.
      intro n hn
      exact (Nat.find_spec hω).2.2 n (by omega)
    have hrewrite :
        (fun n ↦
          if n + 1 < N then binaryDigits x n else if n + 1 = N then false else true) =
          fun n ↦
            if n < N - 1 then binaryDigits x n else if n = N - 1 then false else true := by
      -- Proof comment: rewrite the textbook branch into the tail-replacement normal form.
      funext n
      have hltEq : (n + 1 < N) = (n < N - 1) := by
        apply propext
        omega
      have heqEq : (n + 1 = N) = (n = N - 1) := by
        apply propext
        omega
      simp [hltEq, heqEq]
    -- Proof comment: after the normal-form rewrite, apply the standalone tail-replacement lemma.
    have hbranch :
        binaryDigitsEventuallyOne x =
          fun n ↦
            if n + 1 < N then binaryDigits x n else if n + 1 = N then false else true := by
      simp [binaryDigitsEventuallyOne, hω, N]
    rw [hbranch, hrewrite]
    rw [fromBinary_replace_eventuallyZero (ω := binaryDigits x) (K := N - 1) hdigit htail]
    exact fromBinary_binaryDigits x
  · -- Proof comment: outside the correction set, the textbook digits are the canonical digits.
    simp [binaryDigitsEventuallyOne, hω, fromBinary_binaryDigits]

/-- Sequences that are eventually zero form a countable subset of
`(ℕ → Bool)`. -/
private theorem countable_eventuallyFalseSet :
    ({ω : (ℕ → Bool) | ∃ N, ∀ n ≥ N, ω n = false} : Set (ℕ → Bool)).Countable := by
  let prefixExtension : ∀ N : ℕ, (Fin N → Bool) → (ℕ → Bool) :=
    fun N a n ↦ if hn : n < N then a ⟨n, hn⟩ else false
  have hunion :
      ({ω : (ℕ → Bool) | ∃ N, ∀ n ≥ N, ω n = false} : Set (ℕ → Bool)) =
        ⋃ N : ℕ, Set.range (prefixExtension N) := by
    -- Proof comment: an eventually-false sequence is determined by a cutoff and its finite prefix.
    ext ω
    constructor
    · intro hω
      rcases hω with ⟨N, hN⟩
      refine Set.mem_iUnion.2 ⟨N, Set.mem_range.2 ?_⟩
      refine ⟨fun i ↦ ω i, ?_⟩
      funext n
      by_cases hn : n < N
      · simp [prefixExtension, hn]
      · simp [prefixExtension, hn, hN n (Nat.not_lt.mp hn)]
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨N, hN⟩
      rcases Set.mem_range.1 hN with ⟨a, rfl⟩
      refine ⟨N, ?_⟩
      intro n hn
      simp [prefixExtension, Nat.not_lt.mpr hn]
  rw [hunion]
  refine Set.countable_iUnion fun N ↦ ?_
  exact Set.countable_range (prefixExtension N)

/-- The correction set is countable, hence `volume`-null. -/
private theorem countable_binaryDigitCorrectionSet :
    binaryDigitCorrectionSet.Countable := by
  -- Proof comment: the correction set injects into the countable family of eventually-false
  -- canonical digit sequences.
  refine Set.countable_of_injective_of_countable_image (f := binaryDigits) ?_ ?_
  · intro x hx y hy hxy
    have hdecode := congrArg Real.fromBinary hxy
    simpa [fromBinary_binaryDigits x, fromBinary_binaryDigits y] using hdecode
  · refine countable_eventuallyFalseSet.mono ?_
    intro ω hω
    rcases hω with ⟨x, hx, rfl⟩
    rcases hx with ⟨N, _, _, htail⟩
    exact ⟨N, htail⟩

/-- The dyadic duplication map is almost everywhere equal to the
measurable canonical map, so it is `AEMeasurable`. -/
theorem aemeasurable_dyadicDuplicationReal :
    AEMeasurable (fun x : unitInterval ↦ (dyadicDuplicationMap x : ℝ)) volume := by
  classical
  -- The textbook correction changes the canonical map only on the countable set of
  -- dyadic rationals with terminating binary expansion.
  refine measurable_canonicalDyadicDuplicationReal.aemeasurable.congr ?_
  filter_upwards [countable_binaryDigitCorrectionSet.ae_notMem volume] with x hx
  have hcanon :
      binaryDigitsEventuallyOne x = binaryDigits x := by
    have : ¬ ∃ N, 0 < N ∧ binaryDigits x (N - 1) = true ∧
        ∀ n ≥ N, binaryDigits x n = false := by
      simpa [binaryDigitCorrectionSet] using hx
    simp [binaryDigitsEventuallyOne, this]
  simp [dyadicDuplicationMap, canonicalDyadicDuplicationMap, hcanon]

/-- The base-four digit duplication is a rescaled Cantor function. -/
private theorem duplicatedBaseFourMap_eq_cantorFunction (ω : ℕ → Bool) :
    (duplicatedBaseFourMap ω : ℝ) = (3 / 4 : ℝ) * Cardinal.cantorFunction (1 / 4) ω := by
  -- Proof comment: both sides are the same series after converting the digits `0,3` to
  -- the Boolean coefficients in `Cardinal.cantorFunction`.
  change Real.ofDigits (fun n ↦ duplicatedBaseFourDigit (ω n)) =
    (3 / 4 : ℝ) * Cardinal.cantorFunction (1 / 4) ω
  rw [Real.ofDigits, Cardinal.cantorFunction]
  conv_rhs => rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  cases h : ω n
  · rw [Cardinal.cantorFunctionAux_false h]
    simp [Real.ofDigitsTerm, duplicatedBaseFourDigit, h]
  · rw [Cardinal.cantorFunctionAux_true h]
    have hpown : ((4 : ℝ) ^ n)⁻¹ = (1 / 4 : ℝ) ^ n := by
      simp [one_div, inv_pow]
    calc
      Real.ofDigitsTerm (fun k ↦ duplicatedBaseFourDigit (ω k)) n =
          (3 : ℝ) * ((4 : ℝ) ^ (n + 1))⁻¹ := by
            simp [Real.ofDigitsTerm, duplicatedBaseFourDigit, h]
      _ = (3 / 4 : ℝ) * ((4 : ℝ) ^ n)⁻¹ := by
            rw [pow_succ']
            ring
      _ = (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
            rw [hpown]

/-- The duplicated base-four encoding of a Bernoulli sequence is
injective. -/
private theorem duplicatedBaseFourMap_injective :
    Function.Injective fun ω : ℕ → Bool ↦ (duplicatedBaseFourMap ω : ℝ) := by
  -- Proof comment: after the Cantor-function normalization, injectivity is the standard
  -- `0 < c < 1 / 2` injectivity theorem at `c = 1 / 4`.
  intro ω η hωη
  have hcantor :
      Cardinal.cantorFunction (1 / 4) ω = Cardinal.cantorFunction (1 / 4) η := by
    apply mul_left_cancel₀ (show (3 / 4 : ℝ) ≠ 0 by norm_num)
    simpa [duplicatedBaseFourMap_eq_cantorFunction] using hωη
  exact Cardinal.cantorFunction_injective (c := 1 / 4) (by norm_num) (by norm_num) hcantor

/-- `dyadicDuplicationMap` is injective because the textbook digits
reconstruct the source point. -/
theorem dyadicDuplicationMap_injective :
    Function.Injective dyadicDuplicationMap := by
  -- Proof comment: first recover the textbook digit sequence from the duplicated base-four value,
  -- then decode those digits back to the original point.
  intro x y hxy
  have hdigits : binaryDigitsEventuallyOne x = binaryDigitsEventuallyOne y := by
    apply duplicatedBaseFourMap_injective
    exact congrArg (fun z : unitInterval ↦ (z : ℝ)) hxy
  have hdecode := congrArg Real.fromBinary hdigits
  simpa [fromBinary_binaryDigitsEventuallyOne x, fromBinary_binaryDigitsEventuallyOne y] using hdecode

/-- Every duplicated base-four digit is either `0` or `3`. -/
private theorem duplicatedBaseFourDigit_eq_zero_or_three (b : Bool) :
    duplicatedBaseFourDigit b = 0 ∨ duplicatedBaseFourDigit b = 3 := by
  -- Proof comment: unfold the Boolean branch and inspect the two possible digits.
  cases b <;> simp [duplicatedBaseFourDigit]

/-- Every value of the duplicated-digit map lies in the base-four
Cantor set. -/
theorem dyadicDuplicationMap_mem_quarterCantorSet (x : unitInterval) :
    (dyadicDuplicationMap x : ℝ) ∈ quarterCantorSet := by
  -- Proof comment: the textbook binary digits generate a base-four expansion with digits only
  -- `0` and `3`, so the generic membership lemma applies directly.
  refine ofDigits_mem_quarterCantorSet ?_
  intro n
  exact duplicatedBaseFourDigit_eq_zero_or_three (binaryDigitsEventuallyOne x n)

end Real

namespace ProbabilityTheory

open Real

/-- The image measure of the uniform distribution on `[0,1]` under `dyadicDuplicationMap`. -/
@[expose] noncomputable def dyadicDuplicationMeasure : Measure ℝ :=
  Measure.map (fun x : unitInterval ↦ (dyadicDuplicationMap x : ℝ)) volume

/-- `dyadicDuplicationMeasure` is the pushforward of the uniform measure on `[0,1]` under
`dyadicDuplicationMap`. -/
@[simp] theorem dyadicDuplicationMeasure_eq_map :
    dyadicDuplicationMeasure =
      Measure.map (fun x : unitInterval ↦ (dyadicDuplicationMap x : ℝ)) volume :=
  rfl

/-- The duplicated-digit law can also be obtained by decoding the canonical binary digit law
before applying the duplication map. -/
theorem dyadicDuplicationMeasure_eq_map_fromBinary :
    dyadicDuplicationMeasure =
      Measure.map (fun ω : ℕ → Bool ↦ (dyadicDuplicationMap (Real.fromBinary ω) : ℝ))
        binaryDigitMeasure := by
  -- Proof comment: first rewrite `volume` as the pushforward of the fair Bernoulli measure under
  -- `Real.fromBinary`, then compose the maps using `map_map_of_aemeasurable`.
  rw [dyadicDuplicationMeasure, ← map_fromBinary_binaryDigitMeasure]
  have houter :
      AEMeasurable (fun x : unitInterval ↦ (dyadicDuplicationMap x : ℝ))
        (Measure.map (Real.fromBinary : (ℕ → Bool) → unitInterval)
          binaryDigitMeasure) := by
    simpa [map_fromBinary_binaryDigitMeasure] using aemeasurable_dyadicDuplicationReal
  simpa only [Function.comp_def] using
    AEMeasurable.map_map_of_aemeasurable houter measurable_fromBinary.aemeasurable

/-- The duplicated-digit pushforward has total mass one. -/
instance isProbabilityMeasure_dyadicDuplicationMeasure :
    IsProbabilityMeasure dyadicDuplicationMeasure :=
  Measure.isProbabilityMeasure_map aemeasurable_dyadicDuplicationReal

/-- The duplicated-digit pushforward vanishes on every singleton. -/
instance nullSingletonClass_dyadicDuplicationMeasure : NullSingletonClass dyadicDuplicationMeasure where
  measure_singleton := by
    intro y
    rw [dyadicDuplicationMeasure]
    rw [Measure.map_apply_of_aemeasurable aemeasurable_dyadicDuplicationReal
      (measurableSet_singleton y)]
    by_cases hy : ∃ x : unitInterval, dyadicDuplicationMap x = y
    · rcases hy with ⟨x, rfl⟩
      have hpre :
          (fun z : unitInterval ↦ (dyadicDuplicationMap z : ℝ)) ⁻¹'
              ({(dyadicDuplicationMap x : ℝ)} : Set ℝ) =
            {x} := by
        ext z
        constructor
        · intro hz
          have hEq : dyadicDuplicationMap z = dyadicDuplicationMap x := by
            apply Subtype.ext
            simpa using hz
          exact dyadicDuplicationMap_injective hEq
        · intro hz
          rcases Set.mem_singleton_iff.mp hz with rfl
          simp
      rw [hpre]
      exact Set.Subsingleton.measure_zero Set.subsingleton_singleton volume
    · have hpre :
          (fun z : unitInterval ↦ (dyadicDuplicationMap z : ℝ)) ⁻¹' ({y} : Set ℝ) = ∅ := by
        ext z
        constructor
        · intro hz
          exact False.elim <| hy ⟨z, hz⟩
        · intro hz
          exact False.elim hz
      rw [hpre, measure_empty]

/-- The cumulative distribution function of the duplicated-digit law is continuous. -/
theorem continuous_cdf_dyadicDuplicationMeasure :
    Continuous (cdf dyadicDuplicationMeasure) :=
  cdfContinuousOfNoAtoms dyadicDuplicationMeasure

/-- The image measure is singular with respect to Lebesgue measure on `(0,1]`. -/
theorem dyadicDuplicationMeasure_mutuallySingular_restrict_volume :
    dyadicDuplicationMeasure ⟂ₘ volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  -- Proof comment: use the complement of the base-four Cantor set as the null set for the
  -- pushforward measure and the Cantor set itself as the null set for the restricted volume.
  have h_support :
      dyadicDuplicationMeasure (quarterCantorSetᶜ) = 0 := by
    rw [dyadicDuplicationMeasure]
    rw [Measure.map_apply_of_aemeasurable aemeasurable_dyadicDuplicationReal
      isClosed_quarterCantorSet.isOpen_compl.measurableSet]
    have hpre :
        (fun x : unitInterval ↦ (dyadicDuplicationMap x : ℝ)) ⁻¹' quarterCantorSetᶜ = ∅ := by
      ext x
      constructor
      · intro hx
        exact False.elim <| hx (dyadicDuplicationMap_mem_quarterCantorSet x)
      · intro hx
        exact False.elim hx
    rw [hpre, measure_empty]
  have h_restrict :
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) quarterCantorSet = 0 := by
    -- Proof comment: the Cantor set is Lebesgue-null, so its restriction to `(0,1]` is null as
    -- well.
    rw [Measure.restrict_apply isClosed_quarterCantorSet.measurableSet]
    exact measure_mono_null Set.inter_subset_left volume_quarterCantorSet
  refine Measure.MutuallySingular.mk h_support h_restrict ?_
  intro x hx
  by_cases hmem : x ∈ quarterCantorSet
  · exact Or.inr hmem
  · exact Or.inl hmem

end ProbabilityTheory
