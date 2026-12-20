/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Lift
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic

/-!
# Covariant fibrewise isomorphism classes

The covariant functor of isomorphism classes of the fibres of a cofibered category.
-/

@[expose] public section

open CategoryTheory
open Opposite

universe u v uF vF

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {F : Type uF} [Category.{vF} F]

namespace fiberIsoClassCopresheaf

/-- The opposite fibre object associated to a standard fibre object. -/
def toOpFiber (p : F ⥤ C) {U : C} (x : p.Fiber U) : p.op.Fiber (op U) :=
  ⟨op x.1, congrArg op x.2⟩

/-- The standard fibre object associated to an opposite fibre object. -/
def fromOpFiber (p : F ⥤ C) {U : C} (x : p.op.Fiber (op U)) : p.Fiber U :=
  ⟨unop x.1, congrArg unop x.2⟩

/-- The chosen pushforward of a fibre object along a base morphism. -/
noncomputable def pushforwardObj (p : F ⥤ C) [Functor.IsFibered.InGroupoids p.op]
    {U V : C} (f : U ⟶ V) (x : p.Fiber U) : p.Fiber V :=
  fromOpFiber p ((Cleavage.ofIsFibered p.op).reindexObj f.op (toOpFiber p x))

/-- The chosen strongly co-Cartesian pushforward morphism. -/
noncomputable def pushforwardHom (p : F ⥤ C) [Functor.IsFibered.InGroupoids p.op]
    {U V : C} (f : U ⟶ V) (x : p.Fiber U) : x.1 ⟶ (pushforwardObj p f x).1 :=
  ((Cleavage.ofIsFibered p.op).cartesianHom f.op (toOpFiber p x)).unop

end fiberIsoClassCopresheaf

namespace fiberIsoClassCopresheaf

end fiberIsoClassCopresheaf
end CategoryTheory.Functor
