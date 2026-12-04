/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.OpenImmersion
public import ReasLib.AlgebraicGeometry.BivariantClass.Smooth
public import ReasLib.AlgebraicGeometry.ChowGroup.Intersection.Over

/-!
# Intersection theory for smooth schemes

This module re-exports smoothness over a field, relative dimension for open
immersions, and the bivariant modules used for smooth morphisms. It brings
these together with the intersection theory over a base, where diagonal
pullback geometry relates exterior products to intersection products.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Modules 

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

variable {k : Type u} [Field k]

end AlgebraicGeometry.ChowGroup
