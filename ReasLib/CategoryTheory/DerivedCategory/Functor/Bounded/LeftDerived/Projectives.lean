/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.LeftDerived.Canonical
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KProjective.Bounded.Global
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-above left derived functors and projectives

This module brings together the canonical bounded-above left derived functor and the
framework for computing derived functors on bounded-above K-projective complexes.
The canonical API includes the degree-zero embedding, the total left derived functor,
its degree functors, and a resolution-independent predicate for their degreewise vanishing.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor.KProjective.Bounded

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.LeftDerived.Bounded

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive] [EnoughProjectives A]

end CategoryTheory.Functor.LeftDerived.Bounded

end
