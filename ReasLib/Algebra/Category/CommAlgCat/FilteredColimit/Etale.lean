/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.FilteredColimit
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Étale maps after filtered-colimit base change

This categorical leaf owns the arbitrary filtered-diagram form of étale
descent; preorder-indexed direct-limit specializations live in sibling leaves.

@stack 07RI
-/

@[expose] public section

open CategoryTheory Limits
open scoped TensorProduct

universe u v

namespace CommAlgCat.FilteredColimit.Etale

variable {A : Type u} [CommRing A]
variable {J : Type v} [SmallCategory J] [IsFiltered J]
variable (F : J ⥤ CommAlgCat.{u} A) [HasColimit F]
variable {B C : Type u} [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra A C]

end CommAlgCat.FilteredColimit.Etale
