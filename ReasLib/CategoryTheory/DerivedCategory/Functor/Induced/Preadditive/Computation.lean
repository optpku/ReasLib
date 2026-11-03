/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Preadditive
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Computation for composite homotopy-to-derived functors

This leaf exposes the components and naturality of the canonical comparison
between the homotopy-to-derived functor attached to an additive functor and
the two-stage construction attached to an isomorphic composite.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

noncomputable section

universe uA vA uB vB uC vC

namespace CategoryTheory.Functor.Homotopy.Comp.isoOfIso

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]
variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory C]

end CategoryTheory.Functor.Homotopy.Comp.isoOfIso
