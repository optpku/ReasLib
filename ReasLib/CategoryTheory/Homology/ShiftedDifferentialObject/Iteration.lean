/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Homology.ShiftedDifferentialObject

/-!
# Iterating a Unit-Shifted Differential

A differential `X ⟶ X⟦1⟧` determines a cochain complex whose degree-`n` object is `X⟦n⟧`.
This module owns that construction and its comparison with shifted homology.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory

variable {A : Type u} [Category.{v} A]

section ShiftedDifferentialObject

variable [Abelian A]

section ShiftFunctorPages

variable [HasShift A ℤ]

namespace ShiftedDifferentialObject

namespace Iteration

/-- For the unit shift `X ⟶ X⟦1⟧`, the induced differential on the `n`-th shifted component. -/
@[stacks 0AMI "unit-shift page differential"]
noncomputable def differential
    (X : ShiftedDifferentialObject (shiftFunctor A (1 : ℤ))) (n : ℤ) :
    X.obj⟦n⟧ ⟶ X.obj⟦n + 1⟧ :=
  (X.d⟦n⟧' : X.obj⟦n⟧ ⟶ (shiftFunctor A (1 : ℤ) ⋙ shiftFunctor A n).obj X.obj) ≫
    (shiftFunctorComm A (1 : ℤ) n).hom.app X.obj ≫
    (shiftFunctorAdd A n (1 : ℤ)).inv.app X.obj

/-- The inverse equivalence chosen by
`Iso.isoInverseOfIsoFunctor` is the natural isomorphism from `⟦-1⟧` to the abstract inverse
functor of `⟦1⟧`. -/
private noncomputable abbrev inverseNatIso :
    shiftFunctor A (-1 : ℤ) ≅ (shiftFunctor A (1 : ℤ)).inv :=
  Iso.isoInverseOfIsoFunctor
    (G := shiftEquiv A (1 : ℤ))
    (G' := (shiftFunctor A (1 : ℤ)).asEquivalence)
    (Iso.refl _)

/-- The chosen inverse to the unit shift is canonically
identified with the concrete `(-1)`-shift. -/
private noncomputable def inverseIso (X : A) :
    ((shiftFunctor A (-1 : ℤ)).obj X) ≅ ((shiftFunctor A (1 : ℤ)).inv.obj X) :=
  (inverseNatIso (A := A)).app X

/-- The first object of the shifted-page short complex is the
`n`-shift of the previous page. -/
private noncomputable abbrev firstObjectIso
    (X : ShiftedDifferentialObject (shiftFunctor A (1 : ℤ))) (n : ℤ) :
    X.obj⟦n - 1⟧ ≅ ((shiftFunctor A n).obj ((shiftFunctor A (1 : ℤ)).inv.obj X.obj)) :=
  shiftAdd X.obj n (-1 : ℤ) ≪≫
    shiftComm X.obj n (-1 : ℤ) ≪≫
      (shiftFunctor A n).mapIso (inverseIso (A := A) X.obj)

/-- The third object of the shifted page complex matches the
shifted target object of the associated short complex. -/
private noncomputable abbrev thirdObjectIso
    (X : ShiftedDifferentialObject (shiftFunctor A (1 : ℤ))) (n : ℤ) :
    X.obj⟦n + 1⟧ ≅ ((shiftFunctor A n).obj ((shiftFunctor A (1 : ℤ)).obj X.obj)) :=
  shiftAdd X.obj n (1 : ℤ) ≪≫ (shiftComm X.obj (1 : ℤ) n).symm

end Iteration

end ShiftedDifferentialObject

end ShiftFunctorPages

end ShiftedDifferentialObject

end CategoryTheory
