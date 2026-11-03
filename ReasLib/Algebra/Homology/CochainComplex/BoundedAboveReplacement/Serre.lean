/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded-Above Replacements in a Serre Subcategory

This file records the seeded subcomplex replacement used to compare a Serre
subcategory with the ambient bounded-above derived category.  The epi-lift
condition is supplied through `ObjectProperty.HasEpiLift`.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open HomologicalComplex

universe v u

namespace CochainComplex.Minus.TermsIn

variable {A : Type u} [Category.{v} A] [Abelian A]
variable (P : ObjectProperty A) [P.IsSerreClass] [P.HasEpiLift]

end CochainComplex.Minus.TermsIn
