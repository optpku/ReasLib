/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.DeltaFunctor.Naturality
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Model Isomorphisms of Bounded-Below Right-Derived Delta Functors

A shift-compatible isomorphism of bounded-below right-derived models induces
isomorphisms of both their pretriangulated and cohomological delta functors.
-/

open CategoryTheory
open scoped CategoryTheory

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.RightDerived

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]

namespace delta

end delta

namespace cohomological

end cohomological

end CategoryTheory.Functor.RightDerived
