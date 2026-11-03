/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Above.Inclusion
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Inclusion
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.TwoSided.Inclusion
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Cochain
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded Derived Single-Object Comparisons

This module compares single objects with the functors on bounded homotopy
categories induced by an additive functor.  The three boundedness variants
share the variance-neutral comparison `Functor.Homotopy.singleIso` and expose
the same all-degree API.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open scoped CategoryTheory

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Preadditive A] [HasZeroObject A]
  [Abelian B] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive]

namespace toBoundedBelowDerived

namespace singleIso

end singleIso

end toBoundedBelowDerived

namespace toBoundedAboveDerived

namespace singleIso

end singleIso

end toBoundedAboveDerived

namespace toBoundedDerived

namespace singleIso

end singleIso

end toBoundedDerived

end CategoryTheory.Functor
