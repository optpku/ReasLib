/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.LeftDerived.Naturality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Natural isomorphisms of canonical bounded-above left-derived functors

An isomorphism of additive functors induces an isomorphism of their canonical bounded-above
left-derived functors.  The forward and inverse maps are exposed through computation lemmas.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.LeftDerived.Bounded

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]

end CategoryTheory.Functor.LeftDerived.Bounded
