/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
public import ReasLib.Probability.Distributions.FairCoin
public import ReasLib.Probability.PMF.Uniform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import ReasLib.Probability.Distributions.PMFProduct

/-!
# Binary expansions and fair-coin sequences

The canonical binary digit map on the closed unit interval is measurable and
uses the all-ones sequence at `1`. Binary decoding restricts to a bijection
between the measurable set of canonical sequences and the unit interval, with
a measurable inverse.

The digits of a uniformly distributed point have the law of an independent
sequence of fair coins. Decoding this law recovers uniform measure on the
interval.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 1.
-/

public section

open MeasureTheory

namespace Real

/-- The binary-expansion map `Real.fromBinary` is measurable. -/
theorem measurable_fromBinary :
    Measurable (Real.fromBinary : (ℕ → Bool) → unitInterval) :=
  Real.fromBinary_continuous.measurable

/-- The canonical binary digits of a point of `[0,1]`, using the
constant-one expansion at the endpoint `1`. -/
@[expose] noncomputable def binaryDigits (x : unitInterval) : ℕ → Bool := by
  classical
  exact if (x : ℝ) = 1 then
    fun _ ↦ true
  else
    fun n ↦ finTwoEquiv (Real.digits (x : ℝ) 2 n)

/-- Each canonical binary digit is measurable as a function on
`[0,1]`. -/
private theorem measurable_binaryDigitsCoord (n : ℕ) :
    Measurable (fun x : unitInterval ↦ binaryDigits x n) := by
  classical
  have hs : MeasurableSet {x : unitInterval | (x : ℝ) = 1} := by
    exact (measurable_subtype_coe : Measurable (fun x : unitInterval ↦ (x : ℝ)))
      (measurableSet_singleton (1 : ℝ))
  have hfloor : Measurable (fun x : unitInterval ↦ ⌊(x : ℝ) * 2 ^ (n + 1)⌋₊) := by
    exact (measurable_subtype_coe.mul measurable_const).nat_floor
  have hdigitsFin : Measurable (fun x : unitInterval ↦ Real.digits (x : ℝ) 2 n) := by
    simpa only [Real.digits, Function.comp_def, Nat.cast_ofNat] using
      (Measurable.of_discrete (f := Fin.ofNat 2)).comp hfloor
  have hdigitsBool :
      Measurable (fun x : unitInterval ↦ finTwoEquiv (Real.digits (x : ℝ) 2 n)) := by
    exact (Measurable.of_discrete (f := finTwoEquiv)).comp hdigitsFin
  have hcoord :
      (fun x : unitInterval ↦ binaryDigits x n) =
        fun x : unitInterval ↦
          if (x : ℝ) = 1 then true else finTwoEquiv (Real.digits (x : ℝ) 2 n) := by
    funext x
    by_cases hx : (x : ℝ) = 1 <;> simp [binaryDigits, hx]
  rw [hcoord]
  exact Measurable.ite hs measurable_const hdigitsBool

/-- The coordinate maps of the canonical binary digit function are
measurable, hence the sequence-valued map itself is measurable. -/
theorem measurable_binaryDigits :
    Measurable (binaryDigits : unitInterval → ℕ → Bool) := by
  -- Proof comment: product measurability reduces to the coordinate maps.
  exact Measurable.of_eval measurable_binaryDigitsCoord

/-- The canonical binary digits reconstruct the original point of
`[0,1]`. -/
theorem fromBinary_binaryDigits (x : unitInterval) :
    Real.fromBinary (binaryDigits x) = x := by
  -- Proof comment: split between the endpoint `1`, where the canonical digits are all `true`,
  -- and the interior, where `Real.digits` already gives the canonical binary expansion.
  apply Subtype.ext
  change
    Real.ofDigits
        ((Homeomorph.piCongrRight fun _ ↦ finTwoEquiv.toHomeomorphOfDiscrete.symm)
          (binaryDigits x)) =
      (x : ℝ)
  by_cases hx : (x : ℝ) = 1
  · -- Proof comment: the endpoint branch is exactly the binary identity `0.111... = 1`.
    have hdigits :
        ((Homeomorph.piCongrRight fun _ ↦ finTwoEquiv.toHomeomorphOfDiscrete.symm)
            (binaryDigits x)) =
          fun _ ↦ (1 : Fin 2) := by
      funext n
      simp [Homeomorph.piCongrRight, Equiv.piCongrRight, binaryDigits, hx]
      rfl
    rw [hdigits]
    simpa [hx] using Real.ofDigits_const_last_eq_one' (b := 2) (by norm_num)
  · -- Proof comment: away from `1`, the canonical digits agree with `Real.digits x 2`.
    have hxIco : (x : ℝ) ∈ Set.Ico 0 1 := by
      refine ⟨x.2.1, lt_of_le_of_ne x.2.2 hx⟩
    have hdigits :
        ((Homeomorph.piCongrRight fun _ ↦ finTwoEquiv.toHomeomorphOfDiscrete.symm)
            (binaryDigits x)) =
          fun n ↦ Real.digits (x : ℝ) 2 n := by
      funext n
      change finTwoEquiv.symm (binaryDigits x n) = Real.digits (x : ℝ) 2 n
      simp [binaryDigits, hx]
    rw [hdigits]
    exact Real.ofDigits_digits (b := 2) (by norm_num) hxIco

/-- The canonical binary expansions are exactly the sequences fixed by decoding with
`Real.fromBinary` and re-encoding with `Real.binaryDigits`. -/
@[expose] def binaryDomain : Set (ℕ → Bool) :=
  {ω | binaryDigits (Real.fromBinary ω) = ω}

/-- The canonical binary digits of every point of `[0,1]` belong to the fixed-point domain. -/
theorem binaryDigits_mem_binaryDomain (x : unitInterval) : binaryDigits x ∈ binaryDomain := by
  change binaryDigits (Real.fromBinary (binaryDigits x)) = binaryDigits x
  rw [fromBinary_binaryDigits]

/-- The inverse of binary decoding restricted to the canonical expansions sends each point
of `[0,1]` to its canonical digit sequence in the fixed-point subtype. -/
@[expose] noncomputable def binaryInverse (x : unitInterval) : binaryDomain :=
  ⟨binaryDigits x, binaryDigits_mem_binaryDomain x⟩

/-- The canonical binary domain is measurable, since the fixed-point condition is the
intersection of the equalizers at each Boolean coordinate. -/
theorem measurableSet_binaryDomain : MeasurableSet binaryDomain := by
  have hdomain : binaryDomain =
      ⋂ n : ℕ, {ω : ℕ → Bool | binaryDigits (Real.fromBinary ω) n = ω n} := by
    ext ω
    change (binaryDigits (Real.fromBinary ω) = ω) ↔
      ω ∈ ⋂ n : ℕ, {η : ℕ → Bool | binaryDigits (Real.fromBinary η) n = η n}
    exact ⟨fun h ↦ Set.mem_iInter.mpr (congrFun h), fun h ↦ funext (Set.mem_iInter.mp h)⟩
  rw [hdomain]
  exact MeasurableSet.iInter fun n ↦ measurableSet_eq_fun
    ((measurable_pi_apply n).comp (measurable_binaryDigits.comp measurable_fromBinary))
    (measurable_pi_apply n)

/-- Binary decoding is bijective from the canonical binary domain onto the closed unit interval. -/
theorem bijective_fromBinary_binaryDomain :
    Function.Bijective (fun ω : binaryDomain ↦ Real.fromBinary ω.1) := by
  constructor
  · intro ω η h
    apply Subtype.ext
    exact ω.2.symm.trans ((congrArg binaryDigits h).trans η.2)
  · intro x
    exact ⟨binaryInverse x, fromBinary_binaryDigits x⟩

/-- The inverse of binary decoding into the canonical binary domain is measurable for the
subtype σ-algebra. -/
theorem measurable_binaryInverse : Measurable binaryInverse :=
  measurable_binaryDigits.subtype_mk

/-- The `n`th coordinate of the inverse of binary decoding is the `n`th canonical digit. -/
@[simp] theorem binaryInverse_apply (n : ℕ) (x : unitInterval) :
    (binaryInverse x).1 n = binaryDigits x n :=
  rfl

/-- Composing the inverse of binary decoding with evaluation at `n` gives the `n`th
canonical digit function on the closed unit interval. -/
theorem eval_binaryInverse (n : ℕ) :
    (fun x : unitInterval ↦ (binaryInverse x).1 n) = fun x ↦ binaryDigits x n :=
  rfl

end Real

namespace ProbabilityTheory

open Real

/-- The law of the canonical binary digits of a uniform point of `[0,1]`. -/
@[expose] noncomputable def binaryDigitMeasure : Measure (ℕ → Bool) :=
  Measure.map binaryDigits volume

/-- Pushing `binaryDigitMeasure` forward through `Real.fromBinary`
recovers the uniform measure on `[0,1]`. -/
theorem map_fromBinary_binaryDigitMeasure :
    Measure.map (Real.fromBinary : (ℕ → Bool) → unitInterval) binaryDigitMeasure =
      volume := by
  calc
    Measure.map (Real.fromBinary : (ℕ → Bool) → unitInterval) binaryDigitMeasure =
        Measure.map (Real.fromBinary ∘ binaryDigits) volume := by
          rw [binaryDigitMeasure,
            Measure.map_map measurable_fromBinary measurable_binaryDigits]
    _ = Measure.map (fun x : unitInterval ↦ x) volume := by
          refine Measure.map_congr <| Filter.Eventually.of_forall ?_
          intro x
          exact fromBinary_binaryDigits x
    _ = volume := by simp

open scoped BigOperators ENNReal

private def binaryPrefixValue : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, w =>
    2 * binaryPrefixValue n (fun i ↦ w i.castSucc) + (finTwoEquiv.symm (w (Fin.last n))).val

private theorem binaryPrefixValue_lt (n : ℕ) (w : Fin n → Bool) :
    binaryPrefixValue n w < 2 ^ n := by
  induction n with
  | zero => simp [binaryPrefixValue]
  | succ n ih =>
    have hprefix := ih (fun i ↦ w i.castSucc)
    have hbit := (finTwoEquiv.symm (w (Fin.last n))).isLt
    rw [binaryPrefixValue, pow_succ]
    omega

private theorem binaryDigits_prefix_iff_floor (x : unitInterval) (hx : (x : ℝ) < 1)
    (n : ℕ) (w : Fin n → Bool) :
    (∀ i : Fin n, binaryDigits x i = w i) ↔
      ⌊(x : ℝ) * 2 ^ n⌋₊ = binaryPrefixValue n w := by
  induction n with
  | zero =>
    have hfloor : ⌊(x : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
    simp [binaryPrefixValue, hfloor]
  | succ n ih =>
    have hscale : (x : ℝ) * 2 ^ (n + 1) = 2 * ((x : ℝ) * 2 ^ n) := by
      rw [pow_succ]
      ring
    have hdiv : ⌊(x : ℝ) * 2 ^ (n + 1)⌋₊ / 2 = ⌊(x : ℝ) * 2 ^ n⌋₊ := by
      rw [hscale]
      exact Nat.cast_mul_floor_div_cancel (n := 2) (by decide) _
    have hlast : binaryDigits x n = w (Fin.last n) ↔
        ⌊(x : ℝ) * 2 ^ (n + 1)⌋₊ % 2 = (finTwoEquiv.symm (w (Fin.last n))).val := by
      rw [binaryDigits, ite_eq_right hx.ne, ← Equiv.eq_symm_apply]
      exact ⟨congrArg Fin.val, fun h ↦ Fin.ext (show _ from h)⟩
    rw [Fin.forall_fin_succ']
    change ((∀ i : Fin n, binaryDigits x i = w i.castSucc) ∧
      binaryDigits x n = w (Fin.last n)) ↔ _
    rw [ih (fun i ↦ w i.castSucc), hlast, binaryPrefixValue, ← hdiv]
    have hbit := (finTwoEquiv.symm (w (Fin.last n))).isLt
    omega

/-- The canonical binary digits of a uniform point of `[0,1]` have the law of independent
fair Boolean outcomes. -/
theorem binaryDigitMeasure_eq_sequenceMeasure :
    binaryDigitMeasure = FairCoin.sequenceMeasure := by
  classical
  unfold FairCoin.sequenceMeasure
  refine PMF.eq_infinitePi_toMeasure_of_apply_initialCylinder
    (PMF.uniformOnFintype Bool) binaryDigitMeasure ?_
  intro n w
  have hcylinder : MeasurableSet {ω : ℕ → Bool | ∀ i : Fin n, ω i = w i} := by
    have hset : {ω : ℕ → Bool | ∀ i : Fin n, ω i = w i} =
        ⋂ i : Fin n, {ω : ℕ → Bool | ω i = w i} := by
      ext ω
      simp
    rw [hset]
    refine MeasurableSet.iInter fun i ↦ ?_
    change MeasurableSet ((fun ω : ℕ → Bool ↦ ω (i : ℕ)) ⁻¹' {w i})
    exact (measurableSet_singleton (w i)).preimage (measurable_pi_apply (i : ℕ))
  rw [binaryDigitMeasure, Measure.map_apply measurable_binaryDigits hcylinder]
  let k := binaryPrefixValue n w
  have hk : k + 1 ≤ 2 ^ n := binaryPrefixValue_lt n w
  have hpow : 0 < (2 : ℝ) ^ n := by positivity
  have hkReal : (k : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hk
  let a : unitInterval := ⟨(k : ℝ) / 2 ^ n, div_nonneg (by positivity) hpow.le,
    (div_le_iff₀ hpow).mpr (by linarith)⟩
  let b : unitInterval := ⟨((k : ℝ) + 1) / 2 ^ n, div_nonneg (by positivity) hpow.le,
    (div_le_iff₀ hpow).mpr (by simpa using hkReal)⟩
  have hne : ∀ᵐ x : unitInterval ∂(volume : Measure unitInterval), (x : ℝ) ≠ 1 := by
    simp [ae_iff]
  have hfiber : (binaryDigits ⁻¹' {ω : ℕ → Bool | ∀ i : Fin n, ω i = w i}) =ᵐ[volume]
      Set.Ico a b := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hne] with x hx
    change (∀ i : Fin n, binaryDigits x i = w i) ↔
      (k : ℝ) / 2 ^ n ≤ (x : ℝ) ∧ (x : ℝ) < ((k : ℝ) + 1) / 2 ^ n
    rw [binaryDigits_prefix_iff_floor x (lt_of_le_of_ne x.2.2 hx),
      Nat.floor_eq_iff (mul_nonneg x.2.1 hpow.le), div_le_iff₀ hpow, lt_div_iff₀ hpow]
  rw [measure_congr hfiber, unitInterval.volume_Ico]
  change ENNReal.ofReal (((k : ℝ) + 1) / 2 ^ n - (k : ℝ) / 2 ^ n) = _
  have hwidth : ((k : ℝ) + 1) / 2 ^ n - (k : ℝ) / 2 ^ n = ((2 : ℝ) ^ n)⁻¹ := by
    rw [← sub_div]
    simp
  rw [hwidth, ENNReal.ofReal_inv_of_pos hpow, ENNReal.ofReal_pow (by positivity : 0 ≤ (2 : ℝ))]
  simp [PMF.uniformOnFintype_apply, ENNReal.inv_pow]

end ProbabilityTheory
