/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Exchangeability.Extension
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
import ReasLib.Probability.Exchangeability.Covariance
import ReasLib.Probability.Exchangeability.SingletonIndicators

/-!
# Finite exchangeable families without infinite extensions

For every `n > 1`, uniformly choosing a point of `Fin n` and recording its
singleton indicators gives an exchangeable Boolean family of length `n`.
Any infinite exchangeable extension would retain the negative covariance
of two distinct indicators viewed as real variables, contradicting
nonnegativity of covariance for an infinite exchangeable sequence.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 12.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory

universe u

noncomputable section

/-- The finite one-hot family on `Fin n` is Bool-valued. -/
private def indicatorBoolFamily (n : ℕ) : Fin n → Fin n → Bool :=
  fun i ω ↦ decide (ω = i)

/-- The real-valued singleton-indicator family on `Fin n`. -/
private def indicatorRealFamily (n : ℕ) : Fin n → Fin n → ℝ :=
  finSingletonIndicator n

/-- The uniform probability law on the nonempty finite space `Fin n`.
-/
private def indicatorFamilyLaw (n : ℕ) (hnz : n ≠ 0) : ProbabilityMeasure (Fin n) :=
  uniformFinProbability n hnz

/-- Converting the Bool indicator family to `0/1` reals recovers the
real-valued one-hot family. -/
private theorem indicatorBoolFamily_asReal (n : ℕ) :
    (fun i ω ↦ if indicatorBoolFamily n i ω then (1 : ℝ) else 0) =
      indicatorRealFamily n := by
  funext i ω
  -- Proof comment: the Bool indicator is true exactly at the unique marked atom.
  by_cases h : ω = i
  · simp [indicatorBoolFamily, indicatorRealFamily, finSingletonIndicator, h]
  · simp [indicatorBoolFamily, indicatorRealFamily, finSingletonIndicator, h]

/-- Reading the real-valued one-hot witness through the test
`x = 1` recovers the Bool-valued witness. -/
private theorem indicatorRealFamily_asBool (n : ℕ) :
    (fun i ω ↦ decide (indicatorRealFamily n i ω = (1 : ℝ))) = indicatorBoolFamily n := by
  funext i ω
  -- Proof comment: the real-valued indicator still only takes the values `0` and `1`.
  by_cases h : ω = i
  · simp [indicatorRealFamily, indicatorBoolFamily, finSingletonIndicator, h]
  · simp [indicatorRealFamily, indicatorBoolFamily, finSingletonIndicator, h]

/-- The canonical `0/1` real coding of a Bool-valued sequence. -/
private def boolSequenceAsReal {Ω : Type*} (Y : ℕ → Ω → Bool) : ℕ → Ω → ℝ :=
  fun k ω ↦ if Y k ω then (1 : ℝ) else 0

/-- If one coordinate of a Bool-valued extension agrees with the
finite one-hot witness, then its `0/1` real coding agrees with the real witness. -/
private theorem boolSequenceAsReal_eq_indicatorRealFamily_of_eq
    {n : ℕ} {Y : ℕ → Fin n → Bool} {k : ℕ} {i : Fin n}
    (hYi : Y k = indicatorBoolFamily n i) :
    boolSequenceAsReal Y k = indicatorRealFamily n i := by
  -- Proof comment: first rewrite the chosen coordinate using the witness equality, then collapse
  -- the Bool-to-Real coding with the canonical indicator identity.
  calc
    boolSequenceAsReal Y k = fun ω ↦ if indicatorBoolFamily n i ω then (1 : ℝ) else 0 := by
      funext ω
      simp [boolSequenceAsReal, hYi]
    _ = indicatorRealFamily n i := by
      simpa using
        congrArg (fun F : Fin n → Fin n → ℝ => F i) (indicatorBoolFamily_asReal n)

/-- The finite Bool indicator family is exchangeable under the same
uniform law as the real-valued one-hot family. -/
private theorem indicatorBoolFamily_isExchangeable (n : ℕ) (hnz : n ≠ 0) :
    IsExchangeable (indicatorBoolFamily n)
      (indicatorFamilyLaw n hnz) := by
  have hReal :
      IsExchangeable (indicatorRealFamily n) (indicatorFamilyLaw n hnz) := by
    simpa [indicatorRealFamily, indicatorFamilyLaw] using
      isExchangeable_finSingletonIndicator n hnz
  -- Proof comment: recover the Bool-valued family by postcomposing the real witness with the
  -- measurable test `x = 1`.
  simpa [indicatorRealFamily_asBool] using
    hReal.comp_measurable
      (f := fun x : ℝ ↦ decide (x = (1 : ℝ)))
      (by
        apply measurable_to_bool
        change MeasurableSet {x : ℝ | decide (x = (1 : ℝ)) = true}
        have hSet : {x : ℝ | decide (x = (1 : ℝ)) = true} = ({1} : Set ℝ) := by
          apply Set.ext
          intro x
          change (decide (x = (1 : ℝ)) = true) ↔ x ∈ ({1} : Set ℝ)
          rw [decide_eq_true_eq, Set.mem_singleton_iff]
        rw [hSet]
        exact measurableSet_singleton (1 : ℝ))

/-- The first two coordinates of the real-valued one-hot family have
strictly negative covariance under the uniform law on `Fin n` when `1 < n`. -/
private theorem indicatorRealFamilyFirstTwoCovariance_neg
    (n : ℕ) (hn : 1 < n) (hnz : n ≠ 0) :
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, hn⟩
    cov[indicatorRealFamily n i0, indicatorRealFamily n i1; indicatorFamilyLaw n hnz] < 0 := by
  have hTwoLe : 2 ≤ n := by
    omega
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, hn⟩
  have hi01 : i0 ≠ i1 := by
    intro hEq
    have : (0 : ℕ) = 1 := by
      simpa [i0, i1] using congrArg Fin.val hEq
    omega
  have hEq :
      cov[indicatorRealFamily n i0, indicatorRealFamily n i1; indicatorFamilyLaw n hnz] =
        -((1 : ℝ) / (n - 1 : ℝ)) * Var[indicatorRealFamily n i0; indicatorFamilyLaw n hnz] := by
    simpa [indicatorRealFamily, indicatorFamilyLaw] using
      covariance_finSingletonIndicator_eq_neg_inv_mul_variance n hTwoLe hi01
  have hVarNe :
      Var[indicatorRealFamily n i0; indicatorFamilyLaw n hnz] ≠ 0 := by
    simpa [indicatorRealFamily, indicatorFamilyLaw] using
      variance_finSingletonIndicator_ne_zero n hTwoLe i0
  have hVarNonneg :
      0 ≤ Var[indicatorRealFamily n i0; indicatorFamilyLaw n hnz] := by
    exact variance_nonneg _ _
  have hVarPos :
      0 < Var[indicatorRealFamily n i0; indicatorFamilyLaw n hnz] :=
    lt_of_le_of_ne hVarNonneg hVarNe.symm
  have hCoeffNeg : -((1 : ℝ) / (n - 1 : ℝ)) < 0 := by
    have hDenPos : 0 < (n - 1 : ℝ) := by
      have : (1 : ℝ) < n := by
        exact_mod_cast hn
      linarith
    have hInvPos : 0 < (1 : ℝ) / (n - 1 : ℝ) := by
      positivity
    linarith
  have hNeg :
      cov[indicatorRealFamily n i0, indicatorRealFamily n i1; indicatorFamilyLaw n hnz] < 0 := by
    rw [hEq]
    nlinarith
  simpa [i0, i1] using hNeg

/-- A Bool-valued random variable yields a square-integrable `0/1`
real indicator once it is almost everywhere measurable. -/
private theorem memLp_boolIndicator
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Ω → Bool} (hB : AEMeasurable B μ) :
    MemLp (fun ω ↦ if B ω then (1 : ℝ) else 0) 2 μ := by
  let g : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hg : Measurable g := Measurable.of_discrete
  have hbound :
      ∀ᵐ ω ∂μ, (g ∘ B) ω ∈ Set.Icc (0 : ℝ) 1 := by
    -- Proof comment: the transformed variable only takes the values `0` and `1`.
    filter_upwards with ω
    by_cases hω : B ω
    · simp [g, hω]
    · simp [g, hω]
  have hMeas : AEStronglyMeasurable (g ∘ B) μ :=
    (hg.aemeasurable.comp_aemeasurable hB).aestronglyMeasurable
  exact memLp_of_bounded hbound hMeas 2

/-- The `0/1` real coding of an exchangeable Bool sequence remains
exchangeable. -/
private theorem boolSequenceAsReal_isExchangeable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : ℕ → Ω → Bool}
    (hY : IsExchangeable Y μ) :
    IsExchangeable (boolSequenceAsReal Y) μ := by
  -- Proof comment: postcompose every coordinate with the measurable map `Bool → ℝ`.
  exact hY.comp_measurable (f := fun b : Bool ↦ if b then (1 : ℝ) else 0) Measurable.of_discrete

/-- Each coordinate of the `0/1` real coding of an exchangeable Bool
sequence lies in `L²` under a finite measure. -/
private theorem boolSequenceAsReal_memLp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℕ → Ω → Bool} (hY : IsExchangeable Y μ) :
    ∀ k, MemLp (boolSequenceAsReal Y k) 2 μ := by
  intro k
  -- Proof comment: exchangeability gives the ae-measurability needed for the bounded indicator
  -- lemma.
  exact memLp_boolIndicator ((hY.identDistrib k k).aemeasurable_fst)

/-- Any infinite exchangeable extension of the Bool one-hot witness
forces the first two coded coordinates to have negative covariance. -/
private theorem indicatorBoolFamilyExtensionFirstTwoCovariance_neg
    (n : ℕ) (hn : 1 < n) (hnz : n ≠ 0)
    {Y : ℕ → Fin n → Bool}
    (hY : indicatorBoolFamily n = Y ∘ Fin.valEmbedding) :
    cov[boolSequenceAsReal Y 0, boolSequenceAsReal Y 1; indicatorFamilyLaw n hnz] < 0 := by
  have hZeroLt : 0 < n := by
    omega
  let i0 : Fin n := ⟨0, hZeroLt⟩
  let i1 : Fin n := ⟨1, hn⟩
  have hi01 : i0 ≠ i1 := by
    intro hEq
    have : (0 : ℕ) = 1 := by
      simpa [i0, i1] using congrArg Fin.val hEq
    omega
  have hY0 : Y 0 = indicatorBoolFamily n i0 := by
    -- Proof comment: the extension identity identifies the zeroth coordinate with the zeroth atom.
    have hCoord := congrArg (fun F : Fin n → Fin n → Bool => F i0) hY
    simpa [Function.comp, i0] using hCoord.symm
  have hY1 : Y 1 = indicatorBoolFamily n i1 := by
    -- Proof comment: the same restriction recovers the first coordinate of the finite witness.
    have hCoord := congrArg (fun F : Fin n → Fin n → Bool => F i1) hY
    simpa [Function.comp, i1] using hCoord.symm
  have hZ0 :
      boolSequenceAsReal Y 0 = indicatorRealFamily n i0 :=
    boolSequenceAsReal_eq_indicatorRealFamily_of_eq hY0
  have hZ1 :
      boolSequenceAsReal Y 1 = indicatorRealFamily n i1 :=
    boolSequenceAsReal_eq_indicatorRealFamily_of_eq hY1
  -- Proof comment: once the first two coordinates are normalized, the covariance is the explicit
  -- negative first-two-coordinate covariance from the finite one-hot model.
  simpa [hZ0, hZ1, i0, i1] using indicatorRealFamilyFirstTwoCovariance_neg n hn hnz

/-- The finite one-hot Bool family on `Fin n` has no infinite
exchangeable extension under the uniform law when `1 < n`. -/
private theorem indicatorBoolFamily_hasNoInfiniteExchangeableExtension
    (n : ℕ) (hn : 1 < n) (hnz : n ≠ 0) :
    ¬ HasInfiniteExchangeableExtension (indicatorBoolFamily n)
      (indicatorFamilyLaw n hnz) := by
  intro hExt
  rcases hExt with ⟨Y, hY, hY_ext⟩
  let Z : ℕ → Fin n → ℝ := boolSequenceAsReal Y
  have hZ : IsExchangeable Z (indicatorFamilyLaw n hnz) := by
    -- Proof comment: the `0/1` real coding preserves exchangeability of the hypothetical
    -- extension.
    simpa [Z] using boolSequenceAsReal_isExchangeable hY
  have hZ_memLp : ∀ k, MemLp (Z k) 2 (indicatorFamilyLaw n hnz) := by
    -- Proof comment: each coded coordinate is bounded between `0` and `1`.
    intro k
    dsimp [Z]
    exact boolSequenceAsReal_memLp hY k
  have hZCovNeg :
      cov[Z 0, Z 1; indicatorFamilyLaw n hnz] < 0 := by
    -- The first two coded coordinates agree with those of the finite one-hot family.
    simpa [Z] using indicatorBoolFamilyExtensionFirstTwoCovariance_neg n hn hnz hY_ext
  have hCovNonneg :
      0 ≤ cov[Z 0, Z 1; indicatorFamilyLaw n hnz] := by
    -- The infinite real-coded sequence has nonnegative covariance between these coordinates.
    exact IsExchangeable.covariance_zero_one_nonneg hZ hZ_memLp
  linarith

/-- The sample space `Fin n` lifted to the requested universe. -/
private abbrev liftedIndicatorFamilySpace (n : ℕ) : Type u := ULift.{u} (Fin n)

/-- The lifted probability law obtained from the base uniform law by
`ULift.up`. -/
private abbrev liftedIndicatorFamilyMeasure (n : ℕ) (hnz : n ≠ 0) :
    Measure (liftedIndicatorFamilySpace n) :=
  (indicatorFamilyLaw n hnz : Measure (Fin n)).map ULift.up

/-- The finite Bool witness viewed on the lifted sample space. -/
private abbrev liftedIndicatorBoolFamily (n : ℕ) :
    Fin n → liftedIndicatorFamilySpace n → Bool :=
  fun i ω ↦ indicatorBoolFamily n i ω.down

/-- The lifted measure is still a probability measure. -/
private theorem liftedIndicatorFamilyMeasure_isProbabilityMeasure
    (n : ℕ) (hnz : n ≠ 0) :
    IsProbabilityMeasure (liftedIndicatorFamilyMeasure n hnz) := by
  -- Proof comment: pushing a probability measure forward along `ULift.up` preserves total mass
  -- one.
  change IsProbabilityMeasure
    (((indicatorFamilyLaw n hnz : Measure (Fin n)).map ULift.up))
  infer_instance

/-- Under the lifted probability law, `ULift.down` has the uniform law on `Fin n`. -/
private theorem uliftDownHasLawIndicatorFamily
    (n : ℕ) (hnz : n ≠ 0) :
    HasLaw (ULift.down : liftedIndicatorFamilySpace n → Fin n)
      (indicatorFamilyLaw n hnz : Measure (Fin n))
      (liftedIndicatorFamilyMeasure n hnz) := by
  -- Proof comment: `ULift.down` followed by `ULift.up` is the identity on the base finite space.
  refine ⟨measurable_down.aemeasurable, ?_⟩
  rw [show liftedIndicatorFamilyMeasure n hnz =
      ((indicatorFamilyLaw n hnz : Measure (Fin n)).map ULift.up) by rfl]
  rw [Measure.map_map measurable_down measurable_up]
  rw [show ULift.down ∘ ULift.up = (fun ω : Fin n ↦ ω) by
    funext ω
    rfl]
  exact Measure.map_id'

/-- Under the uniform law on `Fin n`, `ULift.up` has the lifted probability law. -/
private theorem uliftUpHasLawIndicatorFamily
    (n : ℕ) (hnz : n ≠ 0) :
    HasLaw (ULift.up : Fin n → liftedIndicatorFamilySpace n)
      (liftedIndicatorFamilyMeasure n hnz)
      (indicatorFamilyLaw n hnz : Measure (Fin n)) := by
  -- Proof comment: the lifted measure was defined as the pushforward along `ULift.up`.
  exact ⟨measurable_up.aemeasurable, rfl⟩

/-- The lifted Bool witness remains exchangeable under the lifted
measure. -/
private theorem uliftIndicatorBoolFamilyIsExchangeable
    (n : ℕ) (hnz : n ≠ 0) :
    IsExchangeable (liftedIndicatorBoolFamily n)
      (liftedIndicatorFamilyMeasure n hnz) := by
  -- Proof comment: pull back the base exchangeable family along `ULift.down`.
  simpa [liftedIndicatorBoolFamily] using
    (indicatorBoolFamily_isExchangeable n hnz).comp_hasLaw
      (uliftDownHasLawIndicatorFamily n hnz)

/-- An infinite extension of the lifted witness would pull back to an
infinite extension of the base witness. -/
private theorem uliftIndicatorBoolFamilyHasNoInfiniteExchangeableExtension
    (n : ℕ) (hn : 1 < n) (hnz : n ≠ 0) :
    ¬ HasInfiniteExchangeableExtension (liftedIndicatorBoolFamily n)
      (liftedIndicatorFamilyMeasure n hnz) := by
  intro hExt
  have hBaseExt :
      HasInfiniteExchangeableExtension (indicatorBoolFamily n)
        (indicatorFamilyLaw n hnz : Measure (Fin n)) := by
    -- Proof comment: compose the hypothetical lifted extension with `ULift.up` to recover an
    -- extension on the original finite sample space.
    simpa [liftedIndicatorBoolFamily] using
      hExt.comp_hasLaw
        (uliftUpHasLawIndicatorFamily n hnz)
  exact indicatorBoolFamily_hasNoInfiniteExchangeableExtension n hn hnz hBaseExt

/-- For every `n > 1` there is a Bool-valued exchangeable family of length `n` on a
probability space in any universe with no infinite exchangeable extension on that same space.
The family records which singleton was sampled uniformly from `Fin n`. Its first two
coordinates have strictly negative covariance when encoded as `0/1` reals. -/
theorem exists_exchangeable_without_infinite_extension {n : ℕ} (hn : 1 < n) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ)
      (X : Fin n → Ω → Bool),
      IsExchangeable X μ ∧ ¬ HasInfiniteExchangeableExtension X μ := by
  have hnz : n ≠ 0 := by
    omega
  -- Proof comment: package the finite one-hot witness on a lifted copy of `Fin n`, and delegate
  -- exchangeability plus nonextendability to the dedicated transport helpers above.
  refine ⟨liftedIndicatorFamilySpace n, inferInstance,
    liftedIndicatorFamilyMeasure n hnz,
    liftedIndicatorFamilyMeasure_isProbabilityMeasure n hnz,
    liftedIndicatorBoolFamily n,
    uliftIndicatorBoolFamilyIsExchangeable n hnz,
    uliftIndicatorBoolFamilyHasNoInfiniteExchangeableExtension n hn hnz⟩

end

end ProbabilityTheory
