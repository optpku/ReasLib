/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Semigroupal.Unit
public import Mathlib.Algebra.Group.Defs
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Basic.Unique

/-!
# Isomorphisms of cancellable idempotents

`SemigroupalCategory.UnitSeedIso` bundles an isomorphism between two cancellable
idempotents that intertwines their chosen multiplications. Multiplying after
applying the comparison to both tensor factors gives the same morphism as
multiplying first and then applying the comparison.
-/

@[expose] public section

universe v u

namespace CategoryTheory.SemigroupalCategory

variable {C : Type u} [Category.{v} C] [SemigroupalCategory C]

/-- A multiplication-preserving isomorphism between two cancellable idempotents. -/
structure UnitSeedIso (first second : UnitSeed C) where
  /-- The isomorphism between the supplied objects. -/
  iso : first.obj ≅ second.obj
  /-- The isomorphism intertwines the two specified multiplications. -/
  map_mul :
    tensorHom iso.hom iso.hom ≫ second.mul.hom = first.mul.hom ≫ iso.hom

/-- The underlying isomorphism of a unit-seed isomorphism preserves multiplication. -/
theorem UnitSeedIso.spec {first second : UnitSeed C} (comparison : UnitSeedIso first second) :
    tensorHom comparison.iso.hom comparison.iso.hom ≫ second.mul.hom =
      first.mul.hom ≫ comparison.iso.hom := comparison.map_mul

/-- Constructing a unit-seed isomorphism preserves its isomorphism and multiplication square. -/
theorem UnitSeedIso.mk_spec {first second : UnitSeed C} (comparison : first.obj ≅ second.obj)
    (compatibility : tensorHom comparison.hom comparison.hom ≫ second.mul.hom =
      first.mul.hom ≫ comparison.hom) :
    (UnitSeedIso.mk comparison compatibility).iso = comparison ∧
      tensorHom comparison.hom comparison.hom ≫ second.mul.hom =
        first.mul.hom ≫ comparison.hom := ⟨rfl, compatibility⟩

namespace UnitSeedIso

end UnitSeedIso

end CategoryTheory.SemigroupalCategory
