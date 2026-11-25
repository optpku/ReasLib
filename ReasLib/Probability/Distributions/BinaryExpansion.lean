module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor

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
  exact measurable_pi_lambda _ measurable_binaryDigitsCoord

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

end ProbabilityTheory
