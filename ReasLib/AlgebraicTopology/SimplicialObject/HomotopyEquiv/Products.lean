/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Homotopy.Products
public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv
public import ReasLib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

/-!
@stack 08Q4

# Products of simplicial homotopy equivalences

Finite products of simplicial homotopy equivalences are simplicial homotopy equivalences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject.HomotopyEquiv

variable {C : Type u} [Category.{v} C]
variable {T : Type w} [Finite T]
variable {X Y : T → SimplicialObject C}
variable [FunctorCategory.HasPointwiseProduct X]
variable [FunctorCategory.HasPointwiseProduct Y]

namespace piObj

end piObj

namespace piObj

end piObj

end CategoryTheory.SimplicialObject.HomotopyEquiv

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

namespace homotopyEquivalences.products

end homotopyEquivalences.products

end CategoryTheory.SimplicialObject
