/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.GrothendieckGroup.Property
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of Property-Indexed Grothendieck Groups

An exact functor that carries one object property into another induces a map on the corresponding
Grothendieck groups.  This is the functorial counterpart to the inclusion map in
`ObjectProperty.GrothendieckGroup`.
-/

@[expose] public section

open CategoryTheory

universe u₁ v₁ u₂ v₂

namespace CategoryTheory.ObjectProperty.GrothendieckGroup

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]

end CategoryTheory.ObjectProperty.GrothendieckGroup
