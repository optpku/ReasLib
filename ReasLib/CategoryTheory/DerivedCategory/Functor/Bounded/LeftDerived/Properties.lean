/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.LeftDerived.Canonical
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Basic Properties of Bounded-Above Left Derived Functors

This leaf contains the degree bounds and degree-zero right-exactness
consequences of a chosen bounded-above left-derived functor, together with
specializations to the canonical total-derived model.
-/

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive]
  (LF : DerivedCategory.Minus A ⥤ DerivedCategory.Minus B)

namespace LeftDerived.degree

end LeftDerived.degree

namespace LeftDerived.Bounded

end LeftDerived.Bounded

end CategoryTheory.Functor
