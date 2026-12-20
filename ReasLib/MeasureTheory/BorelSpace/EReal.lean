/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.EReal.Abs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Borel measurability of extended-real operations

Absolute value on the extended reals is Borel measurable with values in `ℝ≥0∞`.
The sign, viewed as an extended-real-valued function, is Borel measurable by splitting
the domain into the positive, negative, and zero regions. For a measurable
extended-real-valued function, its absolute value, sign, positive part, and negative
part are all measurable.
-/

public section

/-- The absolute value of an extended real is Borel measurable as a map to `ℝ≥0∞`. -/
theorem EReal.measurable_abs : Measurable (fun x : EReal ↦ EReal.abs x) := by
  refine EReal.measurable_of_measurable_real ?_
  simpa [EReal.abs_def, Function.comp_def] using
    ENNReal.measurable_ofReal.comp continuous_abs.measurable

/-- The sign of an extended real, coerced back to `EReal`, is Borel measurable. -/
theorem EReal.measurable_sign :
    Measurable (fun x : EReal ↦ (SignType.sign x : EReal)) := by
  have hsign :
      (fun x : EReal ↦ (SignType.sign x : EReal)) =
        (Set.Ioi (0 : EReal)).piecewise (fun _ ↦ (1 : EReal))
          ((Set.Iio (0 : EReal)).piecewise (fun _ ↦ (-1 : EReal)) fun _ ↦ (0 : EReal)) := by
    funext x
    rw [sign_apply]
    by_cases hx₁ : 0 < x
    · simp [hx₁, Set.piecewise]
    · by_cases hx₂ : x < 0
      · simp [hx₁, hx₂, Set.piecewise]
      · simp [hx₁, hx₂, Set.piecewise]
  rw [hsign]
  exact Measurable.piecewise (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : EReal)))
    (measurable_const : Measurable fun _ : EReal ↦ (1 : EReal)) <|
      Measurable.piecewise (measurableSet_Iio : MeasurableSet (Set.Iio (0 : EReal)))
        (measurable_const : Measurable fun _ : EReal ↦ (-1 : EReal))
        (measurable_const : Measurable fun _ : EReal ↦ (0 : EReal))

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → EReal}

/-- The positive part of a measurable extended-real-valued function is measurable. -/
theorem Measurable.ereal_posPart (hX : Measurable X) : Measurable (EReal.positivePart X) :=
  hX.max measurable_const

/-- The negative part of a measurable extended-real-valued function is measurable. -/
theorem Measurable.ereal_negPart (hX : Measurable X) : Measurable (EReal.negativePart X) :=
  hX.neg.max measurable_const

/-- The `ℝ≥0∞`-valued absolute value of a measurable extended-real-valued function is measurable. -/
theorem Measurable.ereal_abs (hX : Measurable X) : Measurable fun ω ↦ EReal.abs (X ω) :=
  EReal.measurable_abs.comp hX

/-- The pointwise sign of a measurable extended-real-valued function is measurable as an
`EReal`-valued map with values in `{-1, 0, 1}`. -/
theorem Measurable.ereal_sign (hX : Measurable X) :
    Measurable fun ω ↦ (SignType.sign (X ω) : EReal) :=
  EReal.measurable_sign.comp hX
