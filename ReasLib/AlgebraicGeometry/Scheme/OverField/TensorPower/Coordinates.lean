/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower

/-!
# Coordinates on tensor powers
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

/-- The `i`-th coordinate projection of the degree-`n` cartesian tensor power of a
scheme over a field. -/
noncomputable def coord (X : SchemeOverField k) :
    (n : ℕ) → Fin n → (tensorPower X n ⟶ X)
  | 0, i => Fin.elim0 i
  | n + 1, i =>
      i.cases (fst X (tensorPower X n))
        (fun j ↦ snd X (tensorPower X n) ≫ coord X n j)

/-- The pair of coordinates `(x, x_{i+1})` as a morphism `tensorPower X (r + 1) ⟶ X ⊗ X`. -/
noncomputable def pairCoord (X : SchemeOverField k) (r : ℕ) (i : Fin r) :
    tensorPower X (r + 1) ⟶ X ⊗ X :=
  lift (coord X (r + 1) 0) (coord X (r + 1) i.succ)

end AlgebraicGeometry.SchemeOverField
