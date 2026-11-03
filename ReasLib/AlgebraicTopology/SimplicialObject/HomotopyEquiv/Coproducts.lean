/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Homotopy.Coproducts
public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv
public import ReasLib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

/-!
@stack 08Q4

# Coproducts of simplicial homotopy equivalences

Finite coproducts of simplicial homotopy equivalences are simplicial homotopy equivalences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject.HomotopyEquiv

variable {C : Type u} [Category.{v} C]
variable {T : Type w} [Finite T]
variable {X Y : T → SimplicialObject C}
variable [FunctorCategory.HasPointwiseCoproduct X]
variable [FunctorCategory.HasPointwiseCoproduct Y]

namespace sigmaObj

end sigmaObj

namespace sigmaObj

end sigmaObj

end CategoryTheory.SimplicialObject.HomotopyEquiv

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

namespace homotopyEquivalences.coproducts

end homotopyEquivalences.coproducts

end CategoryTheory.SimplicialObject
