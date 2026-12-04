/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent.Plus
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.Pushforward.BoundedBelow
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.FppfHigherDirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent.Homology
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Naturality

/-!
# Derived pushforward with quasi-coherent cohomology

This module sets up the context for restricting bounded-below derived pushforward
on fppf modules to complexes with quasi-coherent cohomology. It brings together
the bounded-below derived categories, results on quasi-coherence of higher direct
images, and the machinery for comparing cohomology with that in the ambient
derived category.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open CategoryTheory.Functor CategoryTheory.ObjectProperty AlgebraicGeometry.GroupoidsOver
open DerivedCategory DerivedCategory.TStructure
open scoped Bicategory

noncomputable section

universe u

-- Local instance justification (defeq pin): the homotopy localization must use the Abelian and induced additive structures of the fppf module presentation in ModuleDerived.
attribute [local instance 2000] 
  Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms 

-- Local instance justification (defeq pin): ModuleDerived uses this standard localization through fppfModulesHasDerivedCategory, at the same module-category universe.
attribute [local instance 1900] HasDerivedCategory.standard

-- Local instance justification (defeq pin): homotopy-to-derived direct image must select the canonical additivity certificate for the concrete fppf module direct image.

-- Local instance justification (defeq pin): the canonical derived model uses this ordinary-derivability certificate rather than the one inferred from pointwise existence.

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicStack

namespace AlgebraicGeometry.AlgebraicStack.DerivedQCoh

variable {S : Scheme.{u}}

-- Local declaration justification (metaprogramming implementation): private comparison implementations must be exported for the exposed public cohomology comparison.
set_option backward.privateInPublic true

end AlgebraicGeometry.AlgebraicStack.DerivedQCoh

