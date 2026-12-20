/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Fintype.Powerset
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ReasLib.Probability.PMF.Uniform
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rademacher laws and sums of independent signs

The symmetric Rademacher law gives equal mass to `-1` and `1`. Its finite
products are realized by mapping a uniform Boolean cube to sign vectors.
For the sum of the signs, the module computes the probability of zero and gives
a recurrence for the expected absolute value. It also expresses the two masses
of a general sign law in terms of its mean, called the magnetization.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 9, 10, and 23.
-/

set_option backward.isDefEq.respectTransparency false

public section

open MeasureTheory
open scoped BigOperators ProbabilityTheory ENNReal

namespace ProbabilityTheory

/-- The symmetric law on `ℤ` giving mass `1 / 2` to both `1` and `-1`. -/
@[expose]
noncomputable def rademacherMeasure : Measure ℤ :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℤ)) +
    ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤ))

/-- The symmetric Rademacher law is a probability measure on `ℤ`. -/
theorem isProbabilityMeasure_rademacherMeasure :
    IsProbabilityMeasure rademacherMeasure := by
  refine ⟨?_⟩
  have hmass :
      rademacherMeasure Set.univ = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ := by
    simp [rademacherMeasure]
  rw [hmass, ENNReal.inv_two_add_inv_two]

/-- The symmetric Rademacher measure has total mass one. -/
instance instIsProbabilityMeasureRademacherMeasure : IsProbabilityMeasure rademacherMeasure :=
  isProbabilityMeasure_rademacherMeasure

open Classical in
/-- The Rademacher mass of a set is the sum of the half-masses of the points `1` and `-1`
that it contains. -/
@[simp] theorem rademacherMeasure_apply (s : Set ℤ) :
    rademacherMeasure s = (if (1 : ℤ) ∈ s then 1 / 2 else 0) +
      (if (-1 : ℤ) ∈ s then 1 / 2 else 0) := by
  by_cases hpos : (1 : ℤ) ∈ s <;> by_cases hneg : (-1 : ℤ) ∈ s <;>
    simp [rademacherMeasure, smul_eq_mul, hpos, hneg]

/-- The symmetric Rademacher law assigns probability `1 / 2` to the step `1`. -/
theorem rademacherMeasure_apply_singleton_one :
    rademacherMeasure ({1} : Set ℤ) = 1 / 2 := by
  norm_num [rademacherMeasure_apply]

/-- The symmetric Rademacher law is the pushforward of the uniform law on
`Bool` along the map sending `true` to `1` and `false` to `-1`. -/
theorem map_uniformBool_sign_eq_rademacherMeasure :
    Measure.map (fun b : Bool ↦ if b then (1 : ℤ) else -1)
      ((PMF.uniformOnFintype Bool).toMeasure) = rademacherMeasure := by
  -- Proof comment: compare the two measures on singleton atoms `z : ℤ`; only `1` and `-1`
  -- receive positive mass.
  refine Measure.ext_of_singleton ?_
  intro z
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  by_cases hz1 : z = 1
  · subst z
    have hpre : (fun b : Bool ↦ if b then (1 : ℤ) else -1) ⁻¹' {1} = {true} := by
      ext b
      cases b <;> simp
    rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [rademacherMeasure, PMF.uniformOnFintype_apply]
  · by_cases hzneg : z = -1
    · subst z
      have hpre : (fun b : Bool ↦ if b then (1 : ℤ) else -1) ⁻¹' {-1} = {false} := by
        ext b
        cases b <;> simp
      rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simp [rademacherMeasure, PMF.uniformOnFintype_apply]
    · have hpre : (fun b : Bool ↦ if b then (1 : ℤ) else -1) ⁻¹' {z} = ∅ := by
        ext b
        cases b <;> simp [Ne.symm hz1, Ne.symm hzneg]
      simp [hpre, rademacherMeasure, Ne.symm hz1, Ne.symm hzneg]

/-- The `n`-fold product of the symmetric Rademacher law is the
pushforward of the uniform Boolean cube under the coordinatewise sign map. -/
theorem pi_rademacherMeasure_eq_map_uniformBool (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ rademacherMeasure) =
      Measure.map (fun b : Fin n → Bool ↦ fun i : Fin n ↦ if b i then (1 : ℤ) else -1)
        (Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)) := by
  -- Proof comment: push the finite Boolean cube coordinatewise through the sign map and identify
  -- the resulting marginals with `rademacherMeasure`.
  calc
    Measure.pi (fun _ : Fin n ↦ rademacherMeasure)
        = Measure.pi (fun _ : Fin n ↦
            Measure.map (fun b : Bool ↦ if b then (1 : ℤ) else -1)
              ((PMF.uniformOnFintype Bool).toMeasure)) := by
              congr 1
              funext i
              symm
              exact map_uniformBool_sign_eq_rademacherMeasure
    _ = Measure.map (fun b : Fin n → Bool ↦ fun i : Fin n ↦ if b i then (1 : ℤ) else -1)
          (Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)) := by
            symm
            refine Measure.pi_map_pi (hμ := ?_) (fun _ ↦
              (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℤ) else -1)).aemeasurable)
            intro i
            rw [map_uniformBool_sign_eq_rademacherMeasure]
            infer_instance

/-- The Boolean-cube product measure is the uniform measure on the
finite type `Fin n → Bool`. -/
theorem pi_uniformBool_eq_uniformOfFintype (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)) =
      (PMF.uniformOnFintype (Fin n → Bool)).toMeasure := by
  -- Proof comment: identify both measures by their singleton masses; each Boolean word has
  -- weight `2^{-n}` under the product law and under the uniform PMF on the finite cube.
  refine Measure.ext_of_singleton ?_
  intro b
  rw [Measure.pi_singleton]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [PMF.uniformOnFintype_apply, ENNReal.inv_pow]

/-- The `true` coordinates of a Boolean word. -/
private def trueCoordinates {n : ℕ} (b : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ b i

/-- The characteristic word of a finite set recovers that set as its
`true` coordinates. -/
private theorem trueCoordinates_characteristic {n : ℕ} (s : Finset (Fin n)) :
    trueCoordinates (fun i ↦ decide (i ∈ s)) = s := by
  -- Proof comment: a coordinate is marked `true` exactly when it belongs to the chosen subset.
  ext i
  simp [trueCoordinates]

/-- Averaging the two possible next-step absolute values adds exactly the
zero indicator. -/
private theorem absStepAverage_eq_abs_add_zeroIndicator (s : ℤ) :
    (|((s + 1 : ℤ) : ℝ)| + |((s - 1 : ℤ) : ℝ)|) / 2 =
      |(s : ℝ)| + if s = 0 then 1 else 0 := by
  by_cases hs0 : s = 0
  · -- Proof comment: at the origin the two next-step absolute values are both `1`.
    subst hs0
    norm_num
  · by_cases hspos : 0 < s
    · -- Proof comment: on the positive side both `s + 1` and `s - 1` stay nonnegative, so the
      -- absolute values disappear.
      have hs_nonneg : 0 ≤ (s : ℝ) := by exact_mod_cast le_of_lt hspos
      have hs_add_nonneg : 0 ≤ ((s + 1 : ℤ) : ℝ) := by
        have : 0 ≤ s + 1 := by omega
        exact_mod_cast this
      have hs_sub_nonneg : 0 ≤ ((s - 1 : ℤ) : ℝ) := by
        have : 0 ≤ s - 1 := by omega
        exact_mod_cast this
      rw [ite_eq_right hs0, abs_of_nonneg hs_add_nonneg, abs_of_nonneg hs_sub_nonneg,
        abs_of_nonneg hs_nonneg]
      norm_num
    · -- Proof comment: on the negative side both `s + 1` and `s - 1` stay nonpositive, so the
      -- absolute values flip their signs.
      have hsneg : s < 0 := by omega
      have hs_nonpos : (s : ℝ) ≤ 0 := by exact_mod_cast le_of_lt hsneg
      have hs_add_nonpos : (((s + 1 : ℤ) : ℝ)) ≤ 0 := by
        have : s + 1 ≤ 0 := by omega
        exact_mod_cast this
      have hs_sub_nonpos : (((s - 1 : ℤ) : ℝ)) ≤ 0 := by
        have : s - 1 ≤ 0 := by omega
        exact_mod_cast this
      rw [ite_eq_right hs0, abs_of_nonpos hs_add_nonpos, abs_of_nonpos hs_sub_nonpos,
        abs_of_nonpos hs_nonpos]
      have hsCast1 : ((s + 1 : ℤ) : ℝ) = (s : ℝ) + 1 := by norm_num
      have hsCast2 : ((s - 1 : ℤ) : ℝ) = (s : ℝ) - 1 := by norm_num
      rw [hsCast1, hsCast2]
      ring_nf

/-- On the Boolean cube, the absolute sign-sum satisfies the one-step
recursion `E |S_{n+1}| = E |S_n| + P[S_n = 0]`. -/
theorem integral_abs_boolSignSum_succ (n : ℕ) :
    ∫ b : Fin (n + 1) → Bool, |((∑ i, (if b i then (1 : ℤ) else -1) : ℤ) : ℝ)|
      ∂(Measure.pi fun _ : Fin (n + 1) ↦ ((PMF.uniformOnFintype Bool).toMeasure)) =
      ∫ b : Fin n → Bool, |((∑ i, (if b i then (1 : ℤ) else -1) : ℤ) : ℝ)|
        ∂(Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)) +
      (Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)).real
        {b : Fin n → Bool | ∑ i, (if b i then (1 : ℤ) else -1) = 0} := by
  let cube : (m : ℕ) → Measure (Fin m → Bool) :=
    fun m ↦ Measure.pi fun _ : Fin m ↦ ((PMF.uniformOnFintype Bool).toMeasure)
  let signSum : {m : ℕ} → (Fin m → Bool) → ℤ :=
    fun {_} b ↦ ∑ i, (if b i then (1 : ℤ) else -1)
  let absSum : {m : ℕ} → (Fin m → Bool) → ℝ :=
    fun {_} b ↦ |((signSum b : ℤ) : ℝ)|
  let zeroEvent : Set (Fin n → Bool) := {b | signSum b = 0}
  have hProdIntegrable :
      Integrable
        (fun p : Bool × (Fin n → Bool) ↦ absSum
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm p))
        (((PMF.uniformOnFintype Bool).toMeasure).prod (cube n)) := by
    -- Proof comment: the domain is finite, so every real-valued function is integrable.
    exact Integrable.of_finite
  have hInner :
      ∀ tail : Fin n → Bool,
        ∫ head : Bool, absSum
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm (head, tail))
          ∂((PMF.uniformOnFintype Bool).toMeasure) =
          absSum tail + if signSum tail = 0 then 1 else 0 := by
    intro tail
    -- Proof comment: averaging over the new Boolean coordinate is exactly the two-point
    -- arithmetic identity from `absStepAverage_eq_abs_add_zeroIndicator`.
    have hTrue :
        absSum
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm (true, tail)) =
          |(((signSum tail + 1 : ℤ) : ℤ) : ℝ)| := by
      simp [absSum, signSum, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ, add_comm]
    have hFalse :
        absSum
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm (false, tail)) =
          |(((-1 + signSum tail : ℤ) : ℤ) : ℝ)| := by
      simp [absSum, signSum, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ]
    have hStep := absStepAverage_eq_abs_add_zeroIndicator (signSum tail)
    calc
      ∫ head : Bool, absSum
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm (head, tail))
          ∂((PMF.uniformOnFintype Bool).toMeasure)
          =
            ∑ head : Bool,
              ((PMF.uniformOnFintype Bool) head).toReal *
                absSum
                  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm
                    (head, tail)) := by
              simpa [smul_eq_mul] using
                (PMF.integral_eq_sum (PMF.uniformOnFintype Bool)
                  (fun head : Bool ↦ absSum
                    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm
                      (head, tail))))
      _ =
            ((PMF.uniformOnFintype Bool) true).toReal *
                absSum
                  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm
                    (true, tail)) +
              ((PMF.uniformOnFintype Bool) false).toReal *
                absSum
                  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm
                    (false, tail)) := by
              rw [Fintype.sum_bool]
      _ = absSum tail + if signSum tail = 0 then 1 else 0 := by
            rw [hFalse, hTrue]
            have hAdd : (1 : ℝ) + ↑(signSum tail) = ↑(signSum tail) + 1 := by ring
            have hStep' :
                2⁻¹ * |((↑(signSum tail) + 1 : ℝ))| +
                    2⁻¹ * |(((-1 + signSum tail : ℤ) : ℝ))| =
                  absSum tail + if signSum tail = 0 then 1 else 0 := by
              simpa [hAdd, absSum, signSum, PMF.uniformOnFintype_apply, div_eq_mul_inv,
                sub_eq_add_neg, mul_add, mul_comm, add_comm, add_left_comm, add_assoc] using hStep
            simpa using hStep'
  have hZeroEventMeas :
      MeasurableSet zeroEvent := by
    have hSignSumMeas : Measurable (fun b : Fin n → Bool ↦ signSum b) := measurable_of_countable _
    change MeasurableSet ((fun b : Fin n → Bool ↦ signSum b) ⁻¹' ({0} : Set ℤ))
    simpa [zeroEvent] using hSignSumMeas (measurableSet_singleton (0 : ℤ))
  have hZeroEventIntegral :
      ∫ b : Fin n → Bool, (if signSum b = 0 then (1 : ℝ) else 0) ∂cube n =
        (cube n).real zeroEvent := by
    have hIndicator :
        (fun b : Fin n → Bool ↦ if signSum b = 0 then (1 : ℝ) else 0) =
          zeroEvent.indicator (fun _ ↦ (1 : ℝ)) := by
      funext b
      by_cases hb : signSum b = 0 <;> simp [zeroEvent, hb]
    rw [hIndicator]
    exact integral_indicator_one (μ := cube n) hZeroEventMeas
  have hAbsIntegrable : Integrable (fun b : Fin n → Bool ↦ absSum b) (cube n) := by
    -- Proof comment: again, finiteness of the Boolean cube gives integrability for free.
    exact Integrable.of_finite
  have hIndicatorIntegrable :
      Integrable (fun b : Fin n → Bool ↦ if signSum b = 0 then (1 : ℝ) else 0) (cube n) := by
    exact Integrable.of_finite
  have hSplitPres :=
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ ((PMF.uniformOnFintype Bool).toMeasure)) 0).symm
  -- Proof comment: split off the first coordinate, evaluate the inner Boolean average, and then
  -- separate the remaining integral into the old expectation plus the zero-mass term.
  calc
    ∫ b : Fin (n + 1) → Bool, absSum b ∂cube (n + 1)
        =
          ∫ p : Bool × (Fin n → Bool), absSum
              ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm p)
            ∂(((PMF.uniformOnFintype Bool).toMeasure).prod (cube n)) := by
              rw [← hSplitPres.integral_comp']
    _ = ∫ tail : Fin n → Bool,
          ∫ head : Bool, absSum
              ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm (head, tail))
            ∂((PMF.uniformOnFintype Bool).toMeasure)
          ∂cube n := by
            simpa [cube] using integral_prod_symm
              (fun p : Bool × (Fin n → Bool) ↦ absSum
                ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm p))
              hProdIntegrable
    _ = ∫ tail : Fin n → Bool, absSum tail + if signSum tail = 0 then 1 else 0 ∂cube n := by
          simp_rw [hInner]
    _ = ∫ tail : Fin n → Bool, absSum tail ∂cube n +
          ∫ tail : Fin n → Bool, (if signSum tail = 0 then (1 : ℝ) else 0) ∂cube n := by
          rw [integral_add hAbsIntegrable hIndicatorIntegrable]
    _ = ∫ tail : Fin n → Bool, absSum tail ∂cube n + (cube n).real zeroEvent := by
          rw [hZeroEventIntegral]
    _ = ∫ b : Fin n → Bool, |((∑ i, (if b i then (1 : ℤ) else -1) : ℤ) : ℝ)| ∂cube n +
          (cube n).real {b : Fin n → Bool | ∑ i, (if b i then (1 : ℤ) else -1) = 0} := by
          rfl
    _ =
          ∫ b : Fin n → Bool, |((∑ i, (if b i then (1 : ℤ) else -1) : ℤ) : ℝ)|
            ∂(Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)) +
          (Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)).real
            {b : Fin n → Bool | ∑ i, (if b i then (1 : ℤ) else -1) = 0} := by
          rfl

/-- The zero-sign-sum condition is equivalent to having exactly half of
the coordinates equal to `true`. -/
private theorem boolSignSum_eq_zero_iff_two_mul_card_trueCoordinates {n : ℕ} (b : Fin n → Bool) :
    (∑ i, (if b i then (1 : ℤ) else -1)) = 0 ↔ 2 * (trueCoordinates b).card = n := by
  have hSum :
      (∑ i, (if b i then (1 : ℤ) else -1)) =
        (2 : ℤ) * (trueCoordinates b).card - n := by
    calc
      (∑ i, (if b i then (1 : ℤ) else -1))
          = ∑ i, ((if b i then (2 : ℤ) else 0) - 1) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              by_cases hbi : b i <;> simp [hbi]
      _ = (∑ i, (if b i then (2 : ℤ) else 0)) - ∑ i : Fin n, (1 : ℤ) := by
            rw [Finset.sum_sub_distrib]
      _ = (2 : ℤ) * (trueCoordinates b).card - n := by
            have hTwo :
                (∑ i : Fin n, (if b i then (2 : ℤ) else 0)) =
                  (2 : ℤ) * ∑ i : Fin n, (if b i then (1 : ℤ) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro i hi
              by_cases hbi : b i <;> simp [hbi]
            rw [hTwo]
            simp [trueCoordinates, Finset.sum_boole]
  constructor
  · intro hb
    have hInt : (2 : ℤ) * (trueCoordinates b).card - n = 0 := by
      simpa [hSum] using hb
    have hNat : 2 * (trueCoordinates b).card = n := by
      omega
    exact hNat
  · intro hb
    have hInt : (2 : ℤ) * (trueCoordinates b).card = n := by
      exact_mod_cast hb
    have hZero : (2 : ℤ) * (trueCoordinates b).card - n = 0 := sub_eq_zero.mpr hInt
    simpa [hSum] using hZero

/-- Zero-sum Boolean words of length `2 * m` are counted by the
`m`-element subsets of `Fin (2 * m)`. -/
private theorem zeroSumWords_card_eq_powersetCard (m : ℕ) :
    Fintype.card {b : Fin (2 * m) → Bool // ∑ i, (if b i then (1 : ℤ) else -1) = 0} =
      Fintype.card {s : Finset (Fin (2 * m)) // s.card = m} := by
  classical
  refine Fintype.card_congr ?_
  refine
    { toFun := ?_
      invFun := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro b
    -- Proof comment: a zero-sum word has exactly `m` true coordinates.
    refine ⟨trueCoordinates b.1, ?_⟩
    have hDouble :
        2 * (trueCoordinates b.1).card = 2 * m := by
      simpa using (boolSignSum_eq_zero_iff_two_mul_card_trueCoordinates b.1).1 b.2
    omega
  · intro s
    -- Proof comment: the characteristic word of an `m`-element subset has zero sign sum.
    refine ⟨fun i ↦ decide (i ∈ s.1), ?_⟩
    have hCoords :
        trueCoordinates (fun i ↦ decide (i ∈ s.1)) = s.1 := by
      exact trueCoordinates_characteristic s.1
    have hCard :
        (trueCoordinates (fun i ↦ decide (i ∈ s.1))).card = m := by
      rw [hCoords]
      exact s.2
    have hDouble :
        2 * (trueCoordinates (fun i ↦ decide (i ∈ s.1))).card = 2 * m := by
      omega
    have hZero :
        (∑ i, (if (fun i ↦ decide (i ∈ s.1)) i then (1 : ℤ) else -1)) = 0 := by
      exact
        (boolSignSum_eq_zero_iff_two_mul_card_trueCoordinates
          (b := fun i ↦ decide (i ∈ s.1))).2 hDouble
    exact hZero
  · intro b
    -- Proof comment: recovering the characteristic word of the `true` coordinates gives back the
    -- original Boolean word.
    apply Subtype.ext
    funext i
    by_cases hbi : b.1 i
    · simp [trueCoordinates, hbi]
    · simp [trueCoordinates, hbi]
  · intro s
    -- Proof comment: the `true` coordinates of a characteristic word are exactly the original
    -- subset.
    apply Subtype.ext
    exact trueCoordinates_characteristic s.1

/-- The zero-sign-sum event on the Boolean cube has the central-binomial
mass in even dimension and vanishes in odd dimension. -/
theorem uniformBoolSignSum_zeroMass (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ ((PMF.uniformOnFintype Bool).toMeasure)).real
      {b : Fin n → Bool | ∑ i, (if b i then (1 : ℤ) else -1) = 0} =
        if Even n then (Nat.choose n (n / 2) : ℝ) / (2 : ℝ) ^ n else 0 := by
  classical
  have hZeroEventMeas :
      MeasurableSet {b : Fin n → Bool | ∑ i, (if b i then (1 : ℤ) else -1) = 0} := by
    -- Proof comment: the zero-sum event is a singleton preimage under a function on a finite
    -- type, hence measurable.
    have hSignSumMeas :
        Measurable (fun b : Fin n → Bool ↦ ∑ i, (if b i then (1 : ℤ) else -1)) :=
      measurable_of_countable _
    change MeasurableSet ((fun b : Fin n → Bool ↦ ∑ i, (if b i then (1 : ℤ) else -1)) ⁻¹'
      ({0} : Set ℤ))
    simpa using hSignSumMeas (measurableSet_singleton (0 : ℤ))
  by_cases hEven : Even n
  · rcases hEven with ⟨m, hm⟩
    have hm' : n = 2 * m := by
      omega
    rw [hm'] at hZeroEventMeas ⊢
    have hEvenDouble : Even (2 * m) := by
      exact ⟨m, by omega⟩
    have hHalf : (2 * m) / 2 = m := by
      omega
    have hCardZero :
        Fintype.card {b : Fin (2 * m) → Bool // ∑ i, (if b i then (1 : ℤ) else -1) = 0} =
          Nat.choose (2 * m) m := by
      -- Proof comment: count zero-sum words by their `true` coordinates.
      calc
        Fintype.card {b : Fin (2 * m) → Bool // ∑ i, (if b i then (1 : ℤ) else -1) = 0}
            = Fintype.card {s : Finset (Fin (2 * m)) // s.card = m} := by
                exact zeroSumWords_card_eq_powersetCard m
        _ = Nat.choose (2 * m) m := by
              simp [Fintype.card_finset_len]
    have hCardZeroSet :
        Fintype.card
            ↑{b : Fin (2 * m) → Bool | ∑ i, (if b i then (1 : ℤ) else -1) = 0} =
          Nat.choose (2 * m) m := by
      rw [← Nat.card_eq_fintype_card] at hCardZero ⊢
      exact hCardZero
    rw [ite_eq_left hEvenDouble, hHalf]
    rw [pi_uniformBool_eq_uniformOfFintype, Measure.real]
    rw [PMF.toMeasure_uniformOnFintype_apply _ hZeroEventMeas]
    rw [ENNReal.toReal_div, hCardZeroSet]
    simp
  · rw [ite_eq_right hEven]
    have hEmpty :
        {b : Fin n → Bool | ∑ i, (if b i then (1 : ℤ) else -1) = 0} = ∅ := by
      -- Proof comment: in odd dimension the zero-sum equation would force an impossible parity
      -- constraint.
      ext b
      constructor
      · intro hb
        have hCard :
            2 * (trueCoordinates b).card = n :=
          (boolSignSum_eq_zero_iff_two_mul_card_trueCoordinates b).1 hb
        have hnEven : Even n := by
          exact ⟨(trueCoordinates b).card, by omega⟩
        exact (hEven hnEven).elim
      · intro hb
        simp at hb
    simp [hEmpty]

/-- The two-point space `Σ = {-1,1}` underlying the symmetric Rademacher law. -/
inductive RademacherSign
  | negOne
  | one
  deriving DecidableEq, Fintype, Nonempty

open RademacherSign

/-- The two-point sign space carries the measurable structure of all subsets. -/
instance instMeasurableSpaceRademacherSign : MeasurableSpace RademacherSign := ⊤

/-- The measurable structure on the sign space is discrete. -/
instance instDiscreteMeasurableSpaceRademacherSign : DiscreteMeasurableSpace RademacherSign where
  forall_measurableSet _ := MeasurableSpace.measurableSet_top

/-- The uniform probability law on `Σ = {-1,1}`. -/
@[expose]
noncomputable def rademacherUniformLaw : ProbabilityMeasure RademacherSign :=
  ⟨(PMF.uniformOnFintype RademacherSign).toMeasure, inferInstance⟩

/-- The uniform law on the sign space is the measure associated with the uniform PMF. -/
theorem rademacherUniformLaw_toMeasure :
    (rademacherUniformLaw : Measure RademacherSign) =
      (PMF.uniformOnFintype RademacherSign).toMeasure := rfl

/-- The magnetization `m(ν) = ν({1}) - ν({-1})` of a probability law on `Σ = {-1,1}`. -/
@[expose]
noncomputable def rademacherMagnetization (ν : ProbabilityMeasure RademacherSign) : ℝ :=
  (ν {one} : ℝ) - (ν {negOne} : ℝ)

/-- The magnetization of a sign law is the real mass at `1` minus the real mass at `-1`. -/
theorem rademacherMagnetization_def (ν : ProbabilityMeasure RademacherSign) :
    rademacherMagnetization ν = (ν {one} : ℝ) - (ν {negOne} : ℝ) := rfl

/-- The Rademacher sign type has exactly two elements. -/
private theorem rademacherSign_card : Fintype.card RademacherSign = 2 := by
  decide

/-- On a finite discrete space, weighting counting measure by singleton masses reconstructs
the original probability law. -/
private theorem countWithDensity_singletonMass_eq {E : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E] [Fintype E]
    (μ : ProbabilityMeasure E) :
    Measure.count.withDensity (fun a ↦ (μ : Measure E) {a}) = (μ : Measure E) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_count]
  exact Measure.tsum_indicator_apply_singleton (μ : Measure E) s hs

/-- The uniform Rademacher law is counting measure weighted by `1 / 2` on each atom. -/
private theorem rademacherUniformLaw_eq_countWithDensityHalf :
    Measure.count.withDensity (fun _ : RademacherSign ↦ (1 / 2 : ℝ≥0∞)) =
      (rademacherUniformLaw : Measure RademacherSign) := by
  rw [← countWithDensity_singletonMass_eq rademacherUniformLaw]
  congr 1
  funext a
  rw [rademacherUniformLaw_toMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    PMF.uniformOnFintype_apply, rademacherSign_card]
  simp [one_div]

/-- Each singleton under the uniform Rademacher law has real mass `1 / 2`. -/
theorem rademacherUniformLaw_singleton_toReal (a : RademacherSign) :
    ((rademacherUniformLaw : Measure RademacherSign) {a}).toReal = (1 / 2 : ℝ) := by
  rw [← rademacherUniformLaw_eq_countWithDensityHalf, withDensity_apply _ (measurableSet_singleton a),
    setLIntegral_const, Measure.count_singleton, mul_one, ENNReal.toReal_div]
  norm_num

/-- A sign law of magnetization `m` has real masses `(1 + m) / 2` at `1` and
`(1 - m) / 2` at `-1`. -/
theorem rademacherSingletonMasses_eq_halfAffine (ν : ProbabilityMeasure RademacherSign) :
    ((ν : Measure RademacherSign) {one}).toReal = (1 + rademacherMagnetization ν) / 2 ∧
      ((ν : Measure RademacherSign) {negOne}).toReal = (1 - rademacherMagnetization ν) / 2 := by
  have hdisj : Disjoint ({one} : Set RademacherSign) ({negOne} : Set RademacherSign) := by
    simp
  have huniv : ({one} : Set RademacherSign) ∪ ({negOne} : Set RademacherSign) = Set.univ := by
    ext a
    cases a <;> simp
  have hsum : (ν : Measure RademacherSign) {one} + (ν : Measure RademacherSign) {negOne} = 1 := by
    rw [← measure_union hdisj (measurableSet_singleton _), huniv]
    exact ν.prop.measure_univ
  have hsumReal :
      ((ν : Measure RademacherSign) {one}).toReal +
        ((ν : Measure RademacherSign) {negOne}).toReal = 1 := by
    simpa only [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one]
      using congrArg ENNReal.toReal hsum
  have hone_real :
      ((ν : Measure RademacherSign) {one}).toReal = (ν {one} : ℝ) :=
    ProbabilityMeasure.measureReal_eq_coe_coeFn ν {one}
  have hneg_real :
      ((ν : Measure RademacherSign) {negOne}).toReal = (ν {negOne} : ℝ) :=
    ProbabilityMeasure.measureReal_eq_coe_coeFn ν {negOne}
  rw [rademacherMagnetization_def, ← hone_real, ← hneg_real]
  constructor <;> linarith

end ProbabilityTheory
