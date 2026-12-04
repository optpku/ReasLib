/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.RingedTopos
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Flat

/-!
# Flat morphisms of ringed topoi for categories fibred in groupoids

This module brings together the ringed topoi of categories fibred in groupoids over
a scheme and the notion of flatness for morphisms of site-presented ringed topoi.
Flatness means that the source structure sheaf is flat over the inverse image of
the target structure sheaf, or equivalently that extension of scalars along the
structure map is exact.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory FiberedCategoryOver.Groupoids
open scoped Bicategory
noncomputable section
universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}
variable (f : X ⟶ Y) (τ : StandardTopology) [HasSmallAssociatedTypeSections f τ]

end AlgebraicGeometry.GroupoidsOver

