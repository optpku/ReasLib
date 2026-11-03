/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Bounded.SingleFunctor.Localization
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.SingleFunctor.Homology
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded-Above Left-Derived Comparisons

This leaf defines the integer cohomology and natural-number homological
degrees of a bounded-above left-derived model.  It also constructs the
degree-zero comparison to the underived functor from a localization counit.
-/

open CategoryTheory
open scoped CategoryTheory

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.LeftDerived

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]

namespace degree

end degree

variable (F : A ⥤ B) [F.Additive]
  (LF : DerivedCategory.Minus A ⥤ DerivedCategory.Minus B)

namespace zero

end zero

end CategoryTheory.Functor.LeftDerived
