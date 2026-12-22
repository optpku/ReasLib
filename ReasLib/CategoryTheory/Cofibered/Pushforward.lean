/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Intrinsic
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic

/-!
# Pushforwards in categories cofibered in groupoids

A pushforward of `x` along `f` is a lift of `f` through `p`. Under cofiberedness it is strongly
cocartesian and unique up to a unique vertical isomorphism. A choice of pushforwards is a
cleavage of `p.op`.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C]
variable {F : Type u₂} [Category.{v₂} F]

open _root_.CategoryTheory.Functor Fiber

namespace Functor

/-- A chosen strongly cocartesian lift of `f : p.obj x ⟶ V` with domain `x`.
Its target automatically lies over `V`, as witnessed by the inherited `IsHomLift`. -/
abbrev StronglyCocartesianLift (p : F ⥤ C) {x : F} {V : C} (f : p.obj x ⟶ V) :=
  {lift : Under x // p.IsStronglyCocartesian f lift.hom}

namespace StronglyCocartesianLift

variable {p : F ⥤ C} {x : F} {V : C} {f : p.obj x ⟶ V}

/-- The target of the selected strongly cocartesian arrow. -/
abbrev target (lift : StronglyCocartesianLift p f) : F :=
  lift.val.right

/-- The selected strongly cocartesian arrow with domain `x`. -/
abbrev hom (lift : StronglyCocartesianLift p f) : x ⟶ lift.target :=
  lift.val.hom

/-- The selected arrow satisfies the strongly cocartesian predicate over `f`. -/
abbrev isStronglyCocartesian (lift : StronglyCocartesianLift p f) :
    p.IsStronglyCocartesian f lift.hom := lift.property

/-- Construct a selected strongly cocartesian lift from its target, arrow, and property. -/
def mk (target : F) (hom : x ⟶ target) (isStronglyCocartesian : p.IsStronglyCocartesian f hom) :
    StronglyCocartesianLift p f :=
  ⟨Under.mk hom, isStronglyCocartesian⟩

end StronglyCocartesianLift

/-- The arrow of a supplied strongly cocartesian lift is strongly cocartesian. -/
instance instIsStronglyCocartesian_lift (p : F ⥤ C) {x : F} {V : C}
    {f : p.obj x ⟶ V} (l : StronglyCocartesianLift p f) :
    p.IsStronglyCocartesian f l.hom :=
  l.isStronglyCocartesian

/-- A functor cofibered in groupoids admits a cleavage of its opposite. This packages the axiom
of choice used to select pushforwards, via the existing cleavage constructor. -/
noncomputable def cleavageOp (p : F ⥤ C) [IsFibered.InGroupoids p.op] : p.op.Cleavage :=
  Cleavage.ofIsFibered p.op

end Functor

end CategoryTheory
