/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Computations
public import ReasLib.CategoryTheory.Fibered.InSets.Hom
public import ReasLib.CategoryTheory.Fibered.Setoids.Hom

/-!
# Forgetting discrete fibres to setoid fibres

The canonical property-inclusion pseudofunctor from categories fibred in sets to categories
fibred in setoids, with object, morphism, and fibre computation APIs.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Bicategory
open ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace BasedCategory

/- Proof strategy: apply the canonical `Functor.IsDiscreteFibration.inSetoids` instance to each
projection. -/

end BasedCategory

namespace FiberedCategoryOver.Sets

/- Proof strategy: use the object computation for `ObjectProperty.FullSubbicategory.ιOfLE`. -/

/- Proof strategy: specialize `ObjectProperty.FullSubbicategory.ιOfLE.map`. -/

/- Proof strategy: unfold the two owner projections and apply `toSetoids.map.hom`. -/

/- Proof strategy: apply `congrArg BasedFunctor.toFunctor` to `toSetoids.map.toBasedFunctor F`. -/

/- Proof strategy: specialize `ObjectProperty.FullSubbicategory.ιOfLE.map₂`. -/

/- Axiom audit: `Equiv.cast` has no choice-dependent data. The only deferred dependency is the
Prop-valued equality used for transport. -/

end FiberedCategoryOver.Sets

end CategoryTheory
