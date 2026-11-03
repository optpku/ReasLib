/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.LeftDerived.HomologicalDegree.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.LeftDerived.Naturality.Degree
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of canonical homological left-derived degrees

This is the natural-number-indexed specialization of the canonical bounded-above left-derived
degree API.  It is the direct downstream interface for the usual functors `LₙF`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.LeftDerived.Bounded.homologicalDegree

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]

end CategoryTheory.Functor.LeftDerived.Bounded.homologicalDegree
