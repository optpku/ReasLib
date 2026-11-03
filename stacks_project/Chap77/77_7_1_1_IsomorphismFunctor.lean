/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import stacks_project.Chap66.Definition_66_18_1_Site
public import stacks_project.Chap77.«77_7_1_1_BaseChange»

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange.IsomorphismFunctor

/-!
# The isomorphism functor of a module morphism on an algebraic space

This module defines the subterminal functor on schemes over an algebraic space `B` that records
the base changes on which a morphism of quasi-coherent modules is an isomorphism.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}
variable {T : Over S} (a : ofOver T ⟶ B)

#check (AlgebraicGeometry.AlgebraicSpace.SchemeOver B : Type (u + 1))

#check (AlgebraicGeometry.AlgebraicSpace.SchemeOver.mk a : SchemeOver B)

end AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)

variable  (T : SchemeOver B)

end AlgebraicGeometry.AlgebraicSpace.Modules
