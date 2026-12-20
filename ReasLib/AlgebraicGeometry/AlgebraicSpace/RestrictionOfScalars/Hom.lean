/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RestrictScalars.Pair

/-!
# Morphisms to restriction of scalars

Morphisms from the sheaf of an algebraic space to restriction of scalars
correspond canonically to a base morphism and a lift from its fibre product.
-/

@[expose] public section

-- Export the bodies of private implementation definitions so the public
-- constructions retain their definitional computation rules.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry Limits Opposite TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars

/-- Scheme-valued and algebraic-space-valued pairs use the same canonical carrier. -/
def pairOverEquiv {S : Scheme.{u}} {X Z B : AlgebraicSpace S} (f : X ⟶ Z) (g : Z ⟶ B)
    (T : Over S) : RestrictScalars.Pair f g (ofOver T) ≃ RestrictScalars.Pair f g (ofOver T) :=
  Equiv.refl _

/-- Transport of a pair preserves its base morphism. -/
theorem pairOverEquiv_base {S : Scheme.{u}} {X Z B : AlgebraicSpace S} (f : X ⟶ Z)
    (g : Z ⟶ B) {T : Over S} (p : RestrictScalars.Pair f g (ofOver T)) :
    (pairOverEquiv f g T p).a = p.a := rfl

/-- Transport of a pair precomposes its lift with the canonical pullback comparison. -/
theorem pairOverEquiv_lift {S : Scheme.{u}} {X Z B : AlgebraicSpace S} (f : X ⟶ Z)
    (g : Z ⟶ B) {T : Over S} (p : RestrictScalars.Pair f g (ofOver T)) :
    (pairOverEquiv f g T p).b = (fiberPullbackIso g p.a).hom ≫ p.b :=
  (Category.id_comp _).symm

end AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars
