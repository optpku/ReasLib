/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# Approximation of quasi-affine schemes

Finite type subalgebras of an affine ambient ring can preserve a given open immersion and
exhaust that ring under inclusion.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {W : Scheme.{u}} {R : Type u} [CommRing R]

/-- The finite type `ℤ`-subalgebras of `R` for which the map induced by an open immersion
`W ⟶ Spec(R)` remains an open immersion into the smaller spectrum. -/
def finiteTypeZSubalgebraStages (f : W ⟶ Spec (CommRingCat.of R)) : Set (Subalgebra ℤ R) :=
  {A | Algebra.FiniteType ℤ A ∧
    IsOpenImmersion (f ≫ Spec.map (CommRingCat.ofHom A.val.toRingHom))}

/-- Membership in `finiteTypeZSubalgebraStages f` means finite type over `ℤ` together with
the open-immersion property for the induced map to the smaller spectrum. -/
theorem mem_finiteTypeZSubalgebraStages
    (f : W ⟶ Spec (CommRingCat.of R)) (A : Subalgebra ℤ R) :
    A ∈ finiteTypeZSubalgebraStages f ↔
      Algebra.FiniteType ℤ A ∧
        IsOpenImmersion (f ≫ Spec.map (CommRingCat.ofHom A.val.toRingHom)) :=
  Iff.rfl

end AlgebraicGeometry.Scheme.Hom
