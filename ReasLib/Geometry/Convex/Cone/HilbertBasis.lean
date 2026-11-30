module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed

@[expose] public section

namespace PointedCone

/-- A rational family is a Hilbert basis when every integral vector in
its rational cone is a nonnegative integral combination of family members. -/
def IsRationalHilbertBasis {n : ℕ} {ι : Type*} (a : ι → Fin n → ℚ) : Prop :=
  ∀ z : Fin n → ℤ,
    (fun i ↦ (z i : ℚ)) ∈ (PointedCone.hull ℚ (Set.range a) : Set (Fin n → ℚ)) →
      ∃ u : ι →₀ ℕ,
        (fun i ↦ (z i : ℚ)) = u.sum (fun i c ↦ c • a i)

/-- An integral family is a Hilbert basis when its canonical rational
realization is a rational Hilbert basis. -/
abbrev IsIntegralHilbertBasis {n : ℕ} {ι : Type*} (a : ι → Fin n → ℤ) : Prop :=
  IsRationalHilbertBasis (fun i ↦ fun j ↦ (a i j : ℚ))

/-- A set `S ⊆ ℤⁿ` is a Hilbert-basis range of `C` when it is the range of a finite integral
Hilbert-basis family whose real cone is exactly `C`.

This set-level predicate allows Hilbert-basis ranges to be compared by inclusion. -/
def IsHilbertBasisRangeOf {n : ℕ}
    (C : Set (Fin n → ℝ)) (S : Set (Fin n → ℤ)) : Prop :=
  ∃ l : ℕ, ∃ a : Fin l → Fin n → ℤ,
    Set.range a = S ∧
      IsIntegralHilbertBasis a ∧
      (PointedCone.hull ℝ (Set.range fun i ↦ fun j ↦ (a i j : ℝ)) : Set (Fin n → ℝ)) = C

end PointedCone
