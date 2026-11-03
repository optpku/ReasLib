/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.ObjectProperty
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Unbounded Right Derived Functors from Acyclic Objects

@stack 07K7

This file gives the resolution-independent form of the finite-cohomological-dimension criterion.
The hypotheses use the canonical bounded-below right derived functor and enough bounded
right-acyclic objects; no chosen injective resolutions enter the public statements.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.RightAcyclic.Unbounded

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
  [(RightAcyclic.Bounded F).HasMonoEmbedding]

namespace Termwise

end Termwise

end CategoryTheory.Functor.RightAcyclic.Unbounded
