/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.UnitSquare.DivergencePairing
public import Mathlib.Data.EReal.Basic

/-!
# Total variation on the unit square

Total variation is the extended-real supremum of divergence pairings of an
integrable datum against continuously differentiable vector fields with
pointwise norm at most one and zero boundary values. The definition works
on `L¹` classes, and ordinary integrable functions enter through their
canonical `L¹` classes. The comparison lemmas bound the supremum and
identify its value when a test field attains an upper bound.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 8.
-/

public section

noncomputable section

namespace VariationalRegularization.UnitSquare

/-- The total variation of a unit-square `L¹` datum is the supremum in `EReal` of
its divergence pairings against admissible `C¹` test vector fields with pointwise
norm at most `1` and zero boundary values on `[0,1] × [0,1]`. -/
@[expose]
def l1TotalVariation
    (f : UnitSquareL1) : EReal :=
  sSup (Set.range fun v : UnitSquareTestField ↦
    (unitSquareL1DivergencePairing f v : EReal))

/-- The unit-square `L¹` total variation is the supremum of the admissible
divergence pairings, coerced to `EReal`. -/
theorem l1TotalVariation_def
    (f : UnitSquareL1) :
    l1TotalVariation f =
      sSup (Set.range fun v : UnitSquareTestField ↦
        (unitSquareL1DivergencePairing f v : EReal)) := rfl

/-- The total variation of a real function integrable on the unit square is the
supremum of its divergence pairings against `C¹` test vector fields with pointwise
norm at most `1` and zero boundary values. It is computed using the canonical
unit-square `L¹` representative `unitSquareToL1 f hf` and takes values in
`EReal`, allowing `⊤`. -/
@[expose]
def totalVariation
    (f : ℝ × ℝ → ℝ)
    (hf : MeasureTheory.IntegrableOn f unitSquare) : EReal :=
  l1TotalVariation (unitSquareToL1 f hf)

/-- The total variation of an integrable function on the unit square equals
the total variation of its canonical unit-square `L¹` representative. -/
theorem totalVariation_eq_l1TotalVariation
    (f : ℝ × ℝ → ℝ)
    (hf : MeasureTheory.IntegrableOn f unitSquare) :
    totalVariation f hf = l1TotalVariation (unitSquareToL1 f hf) := rfl

/-- The total variation of a function integrable on the unit square is the
supremum of its admissible divergence pairings, coerced to `EReal`. -/
theorem totalVariation_def
    (f : ℝ × ℝ → ℝ)
    (hf : MeasureTheory.IntegrableOn f unitSquare) :
    totalVariation f hf =
      sSup (Set.range fun v : UnitSquareTestField ↦
        (unitSquareDivergencePairing f hf v : EReal)) := rfl

/-- Every admissible divergence pairing of a function integrable on the unit
square is bounded above by its total variation. -/
theorem divergencePairing_le_totalVariation
    (f : ℝ × ℝ → ℝ)
    (hf : MeasureTheory.IntegrableOn f unitSquare)
    (v : UnitSquareTestField) :
    (unitSquareDivergencePairing f hf v : EReal) ≤ totalVariation f hf := by
  rw [totalVariation_def]
  exact le_sSup ⟨v, rfl⟩

/-- An `EReal` upper bound for every admissible divergence pairing of a function
integrable on the unit square also bounds its total variation. -/
theorem totalVariation_le
    (f : ℝ × ℝ → ℝ)
    (hf : MeasureTheory.IntegrableOn f unitSquare)
    {a : EReal}
    (ha : ∀ v : UnitSquareTestField, (unitSquareDivergencePairing f hf v : EReal) ≤ a) :
    totalVariation f hf ≤ a := by
  rw [totalVariation_def]
  refine sSup_le ?_
  rintro _ ⟨v, rfl⟩
  exact ha v

/-- The total variation of a function integrable on the unit square equals
`a` if every admissible divergence pairing is bounded above by `a` and one
admissible test field attains `a`. -/
theorem totalVariation_eq_of_upper_bound_and_attained
    (f : ℝ × ℝ → ℝ)
    (hf : MeasureTheory.IntegrableOn f unitSquare)
    {a : EReal}
    (hupper :
      ∀ v : UnitSquareTestField, (unitSquareDivergencePairing f hf v : EReal) ≤ a)
    (v : UnitSquareTestField)
    (hsharp : (unitSquareDivergencePairing f hf v : EReal) = a) :
    totalVariation f hf = a := by
  apply le_antisymm
  · exact totalVariation_le f hf hupper
  · rw [← hsharp]
    exact divergencePairing_le_totalVariation f hf v

end VariationalRegularization.UnitSquare
