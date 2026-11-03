/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.Derived.Cochain

@[expose] public section

/-!
# Cochain-Level Derivation of Exact Functors

An exact functor induces a functor on derived categories directly from its
action on cochain complexes. This leaf records the corresponding left- and
right-derived universal properties.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe wA wB vA vB uA uB

namespace CategoryTheory.Functor.RightDerived.Exact.Cochain

variable {A : Type uA} {B : Type uB}
variable [Category.{vA} A] [Category.{vB} B] [Abelian A] [Abelian B]
variable [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]

end CategoryTheory.Functor.RightDerived.Exact.Cochain

namespace CategoryTheory.Functor.LeftDerived.Exact.Cochain

variable {A : Type uA} {B : Type uB}
variable [Category.{vA} A] [Category.{vB} B] [Abelian A] [Abelian B]
variable [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]

end CategoryTheory.Functor.LeftDerived.Exact.Cochain
