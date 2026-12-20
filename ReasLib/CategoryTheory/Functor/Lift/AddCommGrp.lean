/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.Category.Grp.Basic

/-!
# Lifting type-valued functors to additive commutative groups

This file packages compatible additive commutative group structures on the values of a
type-valued functor and their associated lift through the forgetful functor from
`AddCommGrpCat`.
-/

@[expose] public section

open CategoryTheory

universe w u v

/-- Additive commutative group structures on the values of a `Type`-valued functor for which
every functorial map is additive. -/
structure CompatibleAddCommGroupStructure {C : Type u} [Category.{w} C]
    (F : C ⥤ Type v) where
  /-- The additive commutative group structure on the value at an object. -/
  addCommGroup (c : C) : AddCommGroup (F.obj c)
  /-- Every map of the functor preserves addition. -/
  map_add {c d : C} (f : c ⟶ d) (x y : F.obj c) :
    F.map f ((addCommGroup c).add x y) =
      (addCommGroup d).add (F.map f x) (F.map f y)

namespace CompatibleAddCommGroupStructure

variable {C : Type u} [Category.{w} C] {F : C ⥤ Type v}

/-- The additive commutative group attached to one value of a compatible pointwise structure. -/
def toAddCommGrpCatObj (hF : CompatibleAddCommGroupStructure F) (c : C) :
    AddCommGrpCat.{v} :=
  @AddCommGrpCat.of (F.obj c) (hF.addCommGroup c)

/-- A functorial map, regarded as a homomorphism between the compatible pointwise additive
commutative groups. -/
def toAddCommGrpCatMap (hF : CompatibleAddCommGroupStructure F) {c d : C} (f : c ⟶ d) :
    hF.toAddCommGrpCatObj c ⟶ hF.toAddCommGrpCatObj d :=
  @AddCommGrpCat.ofHom (F.obj c) (F.obj d) (hF.addCommGroup c) (hF.addCommGroup d) <|
    @AddMonoidHom.mk' (F.obj c) (F.obj d) (hF.addCommGroup d).toAddGroup
      (hF.addCommGroup c).toAddZeroClass (F.map f) (hF.map_add f)

end CompatibleAddCommGroupStructure
