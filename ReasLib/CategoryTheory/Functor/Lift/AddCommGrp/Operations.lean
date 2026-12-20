/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import ReasLib.CategoryTheory.Functor.Lift.AddCommGrp

/-!
# Operation presentations of additive commutative group functor lifts

This module records the usual `0`, `-`, and `+` presentations of an additive commutative group
structure on a fixed type-valued functor.  Each presentation is equivalent to a lift through
`forget AddCommGrpCat`; no site or sheaf structure is involved.
-/

@[expose] public section

open CategoryTheory

universe w u v

/-- Natural `0`, `-`, and `+` operations on a type-valued functor satisfying the additive
commutative group axioms pointwise. -/
structure CompatibleAddCommGroupMaps {C : Type u} [Category.{w} C] (F : C ⥤ Type v) where
  /-- The zero section as a map from the singleton-valued functor. -/
  zero : ((Functor.const C).obj (PUnit : Type v) : C ⥤ Type v) ⟶ F
  /-- The additive inverse map. -/
  neg : F ⟶ F
  /-- The addition map. -/
  add : F ⨯ F ⟶ F
  /-- Zero is a left identity on every value of the functor. -/
  zero_add (c : C) (x : F.obj c) :
    add.app c (FunctorToTypes.prodMk (zero.app c PUnit.unit) x) = x
  /-- Zero is a right identity on every value of the functor. -/
  add_zero (c : C) (x : F.obj c) :
    add.app c (FunctorToTypes.prodMk x (zero.app c PUnit.unit)) = x
  /-- Addition is associative on every value of the functor. -/
  add_assoc (c : C) (x y z : F.obj c) :
    add.app c (FunctorToTypes.prodMk (add.app c (FunctorToTypes.prodMk x y)) z) =
      add.app c (FunctorToTypes.prodMk x (add.app c (FunctorToTypes.prodMk y z)))
  /-- Every section has a left additive inverse. -/
  add_left_neg (c : C) (x : F.obj c) :
    add.app c (FunctorToTypes.prodMk (neg.app c x) x) = zero.app c PUnit.unit
  /-- Addition is commutative on every value of the functor. -/
  add_comm (c : C) (x y : F.obj c) :
    add.app c (FunctorToTypes.prodMk x y) = add.app c (FunctorToTypes.prodMk y x)

/-- Natural `0`, `-`, and `+` operations together with the pointwise additive commutative groups
that they define. -/
structure CompatibleAddCommGroupMapStructure {C : Type u} [Category.{w} C]
    (F : C ⥤ Type v) where
  /-- The zero section as a map from the singleton-valued functor. -/
  zero : ((Functor.const C).obj (PUnit : Type v) : C ⥤ Type v) ⟶ F
  /-- The additive inverse map. -/
  neg : F ⟶ F
  /-- The addition map. -/
  add : F ⨯ F ⟶ F
  /-- The pointwise additive commutative group structures. -/
  addCommGroup (c : C) : AddCommGroup (F.obj c)
  /-- The zero map agrees with the pointwise zero. -/
  zero_eq (c : C) : zero.app c PUnit.unit = (addCommGroup c).zero
  /-- The inverse map agrees with the pointwise additive inverse. -/
  neg_eq (c : C) (x : F.obj c) : neg.app c x = (addCommGroup c).neg x
  /-- The addition map agrees with pointwise addition. -/
  add_eq (c : C) (x y : F.obj c) :
    add.app c (FunctorToTypes.prodMk x y) = (addCommGroup c).add x y

/-- An addition map together with the pointwise additive commutative groups it defines. -/
structure CompatibleAdditionMapStructure {C : Type u} [Category.{w} C] (F : C ⥤ Type v) where
  /-- The addition map. -/
  add : F ⨯ F ⟶ F
  /-- The pointwise additive commutative group structures. -/
  addCommGroup (c : C) : AddCommGroup (F.obj c)
  /-- The addition map agrees with pointwise addition. -/
  add_eq (c : C) (x y : F.obj c) :
    add.app c (FunctorToTypes.prodMk x y) = (addCommGroup c).add x y

namespace CategoryTheory.FunctorToTypes

variable {C : Type u} [Category.{w} C] {F G : C ⥤ Type v}

end CategoryTheory.FunctorToTypes

namespace CompatibleAddCommGroupStructure

variable {C : Type u} [Category.{w} C] {F : C ⥤ Type v}

end CompatibleAddCommGroupStructure

namespace CompatibleAddCommGroupMaps

variable {C : Type u} [Category.{w} C] {F : C ⥤ Type v}

end CompatibleAddCommGroupMaps

namespace CompatibleAddCommGroupMapStructure

variable {C : Type u} [Category.{w} C] {F : C ⥤ Type v}

end CompatibleAddCommGroupMapStructure

namespace CompatibleAdditionMapStructure

variable {C : Type u} [Category.{w} C] {F : C ⥤ Type v}

end CompatibleAdditionMapStructure

namespace CompatibleAddCommGroupMaps

end CompatibleAddCommGroupMaps

namespace CompatibleAddCommGroupMapStructure

end CompatibleAddCommGroupMapStructure

namespace CompatibleAdditionMapStructure

end CompatibleAdditionMapStructure
