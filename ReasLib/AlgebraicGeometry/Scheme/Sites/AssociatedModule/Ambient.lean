/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.FullyFaithful
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.StandardSmall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Zariski.Flat

/-!
# Associated-module functors with ambient module-sheaf codomain

The canonical associated-module functors naturally land in a quasi-coherent
full subcategory.  This module records their composites with the inclusion
into all module sheaves and the categorical properties of those composites.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.AssociatedModule

end AlgebraicGeometry.Scheme.AssociatedModule
