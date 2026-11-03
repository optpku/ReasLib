/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.Pushforward
public import ReasLib.CategoryTheory.Adjunction.Derived.ExactLeft

@[expose] public section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.GroupoidsOver ComplexShape
open scoped Bicategory

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.AlgebraicStack

-- Local instance justification (defeq pin): the homotopy localization must use the Abelian and induced additive structures of the fppf module presentation in ModuleDerived.
attribute [local instance 2000] 
  Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms 

-- Local instance justification (defeq pin): ModuleDerived uses this standard localization through fppfModulesHasDerivedCategory, at the same module-category universe.
attribute [local instance 1900] HasDerivedCategory.standard

-- Local instance justification (defeq pin): homotopy-to-derived direct image must select the canonical additivity certificate for the concrete fppf module direct image.

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

end AlgebraicGeometry.AlgebraicStack
