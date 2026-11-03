/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.EtaleLocal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Stalk
public import ReasLib.RingTheory.Gorenstein.Local

/-!
# Fibre-stalk Gorenstein property of morphisms of scheme germs

The local ring of the fibre at the distinguished source point is a Gorenstein
local ring exactly when any representative has that property. This property
is invariant under étale localization on source and target.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Germ.MorphismProperty

end AlgebraicGeometry.Scheme.Germ.MorphismProperty
