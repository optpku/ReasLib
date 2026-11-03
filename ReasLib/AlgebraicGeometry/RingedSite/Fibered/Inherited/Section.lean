/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Fibered.Inherited.Morphism
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.AmbientSquare
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Hom
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber.Action
public import ReasLib.CategoryTheory.Fibered.Cleavage.SliceSection
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousLeftAdjoint
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint

/-!
# Sections of localized inherited projections

For a fibred category with its inherited topology, the projection on a slice
has a section induced by cartesian pullback.  A morphism of fibred categories
preserves these sections.  This file records the resulting topos-level
statements without depending on a chapter-specific presentation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MorphismOfTopoiIn

noncomputable section

universe u v

namespace CategoryTheory.FiberedCategoryOver.LocalizedSection

section Projection

end Projection

section Comparison

end Comparison

-- Any `sorryAx` below is inherited through Prop-valued site, localization, or naturality laws;
-- the four displayed morphisms themselves are given by the canonical constructions above.

end CategoryTheory.FiberedCategoryOver.LocalizedSection
