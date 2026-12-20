/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
import ReasLib.MeasureTheory.MeasurableSpace.Generate
import Mathlib.Tactic.FinCases

/-!
# Counterexamples to uniqueness on generating families

On a four-point space, the sets `{0, 1}` and `{1, 2}` generate the full
σ-algebra but fail to form a π-system. Two distinct probability measures,
supported on the even and odd points respectively, agree on both generators.

On a two-point space, the mass of `{0}` determines a probability measure
because the total mass is fixed. The zero measure and the Dirac measure
at `1` illustrate failure of uniqueness for finite measures even on this
generating π-system.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 1.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory.UniquenessCounterexamples

namespace FourPoint

/-- The generator consisting of points `0` and `1` in `Fin 4`. -/
def leftGenerator : Set (Fin 4) := {0, 1}

/-- The generator consisting of points `1` and `2` in `Fin 4`. -/
def rightGenerator : Set (Fin 4) := {1, 2}

/-- The family consisting of the two generators `{0, 1}` and `{1, 2}` in `Fin 4`. -/
def generators : Set (Set (Fin 4)) := {leftGenerator, rightGenerator}

/-- The measure with half of its mass at each of the points `0` and `2` in `Fin 4`. -/
noncomputable def evenMass : Measure (Fin 4) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

/-- The measure with half of its mass at each of the points `1` and `3` in `Fin 4`. -/
noncomputable def oddMass : Measure (Fin 4) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 3

/-- The sets `{0, 1}` and `{1, 2}` separate the points of `Fin 4` and generate its full σ-algebra. -/
theorem generateFrom_eq_top : MeasurableSpace.generateFrom generators = ⊤ := by
  apply MeasurableSpace.generateFrom_eq_top_of_separates
  intro x y h
  have hLeft := h leftGenerator (by simp [generators])
  have hRight := h rightGenerator (by simp [generators])
  fin_cases x <;> fin_cases y <;> simp [leftGenerator, rightGenerator] at hLeft hRight ⊢

/-- The two generators on `Fin 4` are not a π-system because their nonempty intersection
`{1}` is absent from the family. -/
theorem not_isPiSystem : ¬ IsPiSystem generators := by
  intro h_pi
  have h_inter_mem :
      leftGenerator ∩ rightGenerator ∈ generators := by
    have h_nonempty : (leftGenerator ∩ rightGenerator : Set (Fin 4)).Nonempty := by
      refine ⟨1, by simp [leftGenerator, rightGenerator]⟩
    exact h_pi leftGenerator (by simp [generators]) rightGenerator
      (by simp [generators]) h_nonempty
  have h_mem :
      ({1} : Set (Fin 4)) ∈ generators := by
    have h_inter :
        leftGenerator ∩ rightGenerator = ({1} : Set (Fin 4)) := by
      ext x
      fin_cases x <;> simp [leftGenerator, rightGenerator]
    simpa [h_inter] using h_inter_mem
  rcases (by simpa [generators] using h_mem :
      ({1} : Set (Fin 4)) = leftGenerator ∨ ({1} : Set (Fin 4)) = rightGenerator) with
    h_eq | h_eq
  · have : (0 : Fin 4) ∈ ({1} : Set (Fin 4)) := by
      exact h_eq.symm ▸ by simp [leftGenerator]
    simp at this
  · have : (2 : Fin 4) ∈ ({1} : Set (Fin 4)) := by
      exact h_eq.symm ▸ by simp [rightGenerator]
    simp at this

/-- The half-weighted Dirac masses at `0` and `2` give total mass one. -/
instance instIsProbabilityMeasureEvenMass : IsProbabilityMeasure evenMass := by
  refine ⟨?_⟩
  simpa [evenMass, Measure.add_apply, Measure.smul_apply, smul_eq_mul, one_div] using
    ENNReal.inv_two_add_inv_two

/-- The half-weighted Dirac masses at `1` and `3` give total mass one. -/
instance instIsProbabilityMeasureOddMass : IsProbabilityMeasure oddMass := by
  refine ⟨?_⟩
  simpa [oddMass, Measure.add_apply, Measure.smul_apply, smul_eq_mul, one_div] using
    ENNReal.inv_two_add_inv_two

/-- The two probability measures on `Fin 4` differ on the singleton `{0}`. -/
theorem evenMass_ne_oddMass : evenMass ≠ oddMass := by
  intro h_eq
  have h_apply : evenMass ({0} : Set (Fin 4)) = oddMass ({0} : Set (Fin 4)) :=
    congrArg (fun μ : Measure (Fin 4) ↦ μ ({0} : Set (Fin 4))) h_eq
  simp [evenMass, oddMass, Measure.add_apply, Measure.smul_apply, smul_eq_mul, one_div] at h_apply

/-- The measure supported on `0` and `2` assigns mass one half to `{0, 1}` via point `0`. -/
theorem evenMass_apply_leftGenerator : evenMass leftGenerator = (1 / 2 : ℝ≥0∞) := by
  simp [evenMass, leftGenerator, Measure.add_apply, Measure.smul_apply, smul_eq_mul]

/-- The measure supported on `1` and `3` assigns mass one half to `{0, 1}` via point `1`. -/
theorem oddMass_apply_leftGenerator : oddMass leftGenerator = (1 / 2 : ℝ≥0∞) := by
  simp [oddMass, leftGenerator, Measure.add_apply, Measure.smul_apply, smul_eq_mul]

/-- The measure supported on `0` and `2` assigns mass one half to `{1, 2}` via point `2`. -/
theorem evenMass_apply_rightGenerator : evenMass rightGenerator = (1 / 2 : ℝ≥0∞) := by
  simp [evenMass, rightGenerator, Measure.add_apply, Measure.smul_apply, smul_eq_mul]

/-- The measure supported on `1` and `3` assigns mass one half to `{1, 2}` via point `1`. -/
theorem oddMass_apply_rightGenerator : oddMass rightGenerator = (1 / 2 : ℝ≥0∞) := by
  simp [oddMass, rightGenerator, Measure.add_apply, Measure.smul_apply, smul_eq_mul]

end FourPoint

namespace TwoPoint

/-- The singleton generator `{0}` in `Fin 2`. -/
def generator : Set (Fin 2) := {0}

/-- The family whose only member is the singleton `{0}` in `Fin 2`. -/
def generators : Set (Set (Fin 2)) := {generator}

/-- The Dirac measure at point `1` in `Fin 2`. -/
noncomputable abbrev diracOne : Measure (Fin 2) := Measure.dirac 1

/-- The singleton `{0}` separates the two points of `Fin 2` and generates the full σ-algebra. -/
theorem generateFrom_eq_top : MeasurableSpace.generateFrom generators = ⊤ := by
  apply MeasurableSpace.generateFrom_eq_top_of_separates
  intro x y h
  have hGenerator := h generator (by simp [generators])
  fin_cases x <;> fin_cases y <;> simp [generator] at hGenerator ⊢

/-- Two probability measures on `Fin 2` are equal if they assign the same mass to `{0}`.
Their common total mass then also determines the mass of the complementary singleton. -/
theorem probabilityMeasure_eq_of_apply_generator_eq
    (μ ν : Measure (Fin 2)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h_apply : μ generator = ν generator) : μ = ν := by
  have h_generate : (inferInstance : MeasurableSpace (Fin 2)) =
      MeasurableSpace.generateFrom generators :=
    generateFrom_eq_top.symm
  refine ext_of_generate_finite generators h_generate (IsPiSystem.singleton generator) ?_ ?_
  · intro s hs
    simp [generators] at hs
    simpa [hs] using h_apply
  · simp

/-- The zero measure and the Dirac measure at `1` on `Fin 2` are distinct. -/
theorem zero_ne_diracOne : (0 : Measure (Fin 2)) ≠ diracOne :=
  (Measure.dirac_ne_zero (a := (1 : Fin 2))).symm

/-- The zero measure and the Dirac measure at `1` both assign mass zero to `{0}` in `Fin 2`. -/
theorem zero_apply_generator_eq_diracOne : (0 : Measure (Fin 2)) generator = diracOne generator := by
  simp [generator, diracOne]

end TwoPoint

end MeasureTheory.UniquenessCounterexamples
