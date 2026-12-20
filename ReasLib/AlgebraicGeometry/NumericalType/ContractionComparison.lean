/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType.MinusOneIndex
public import ReasLib.AlgebraicGeometry.NumericalType.Genus
public import ReasLib.AlgebraicGeometry.NumericalType.Picard
public import Mathlib.Data.Rat.Cast.Order

/-!
# Genus and coordinate formulas for contraction

The genus expression for a retained component is computed over the rationals from its
original genus, the old and new weights, and its intersection with the contracted component.

The integral linear map used for Picard comparison is defined on coordinate vectors.
After reindexing, each new coordinate combines the original retained coordinate and the
contracted coordinate, with coefficients given by the original weight and intersection
entry divided by the new weight, respectively.
-/

@[expose] public section

namespace NumericalType

/-- The rational genus expression for a surviving component with specified weight. -/
def contractionGenus (T : NumericalType) (i k : Fin T.n) (w : ℕ) : ℚ :=
  (T.weight i : ℚ) / (w : ℚ) * ((T.componentGenus i : ℚ) - 1) + 1 +
    ((T.intersection i k : ℚ) ^ 2 - (T.weight k : ℚ) * (T.intersection i k : ℚ)) /
      (2 * (w : ℚ) * (T.weight k : ℚ))

/-- The rational genus expression is not a truncating integer quotient. -/
theorem contractionGenus_eq (T : NumericalType) (i k : Fin T.n) (w : ℕ) :
    contractionGenus T i k w =
      (T.weight i : ℚ) / (w : ℚ) * ((T.componentGenus i : ℚ) - 1) + 1 +
        ((T.intersection i k : ℚ) ^ 2 - (T.weight k : ℚ) * (T.intersection i k : ℚ)) /
          (2 * (w : ℚ) * (T.weight k : ℚ)) := rfl

/-- The integral coordinate map inducing Picard comparison for any dividing retained weights. -/
def contractionCoordinates (T U : NumericalType)
    (e : Fin (T.n - 1 + 1) ≃ Fin T.n) (f : Fin (T.n - 1) ≃ Fin U.n) :
    (Fin T.n → ℤ) →ₗ[ℤ] (Fin U.n → ℤ) :=
  LinearMap.pi fun j ↦
    ((T.weight (e (f.symm j).castSucc) : ℤ) / (U.weight j : ℤ)) •
        LinearMap.proj (e (f.symm j).castSucc) +
      (T.intersection (e (Fin.last (T.n - 1))) (e (f.symm j).castSucc) /
        (U.weight j : ℤ)) • LinearMap.proj (e (Fin.last (T.n - 1)))

/-- The comparison on vectors is given by the two-term coordinate formula. -/
theorem contractionCoordinates_apply (T U : NumericalType)
    (e : Fin (T.n - 1 + 1) ≃ Fin T.n) (f : Fin (T.n - 1) ≃ Fin U.n)
    (v : Fin T.n → ℤ) (j : Fin U.n) :
    contractionCoordinates T U e f v j =
      (T.weight (e (f.symm j).castSucc) : ℤ) / (U.weight j : ℤ) *
          v (e (f.symm j).castSucc) +
        T.intersection (e (Fin.last (T.n - 1))) (e (f.symm j).castSucc) /
          (U.weight j : ℤ) * v (e (Fin.last (T.n - 1))) := rfl

end NumericalType
