/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Functor
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.LeftDerived.Canonical
import Mathlib.Tactic.CrossRefAttribute

/-!
# Maps out of bounded-above left-derived values

This file turns a morphism of bounded-above cochain complexes `F(K) ⟶ G` into the canonical
morphism `LF(K) ⟶ G` in the bounded-above derived category.  It owns the comparison between
termwise mapping before the homotopy quotient and the induced bounded homotopy functor.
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
  (F : A ⥤ B) [F.Additive]

end CategoryTheory.Functor.LeftDerived.Bounded
