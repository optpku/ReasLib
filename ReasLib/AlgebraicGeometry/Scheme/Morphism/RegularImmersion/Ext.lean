/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion

/-!
# Ext vanishing for regular closed immersions

Ext from the pushforward along a regular closed immersion to a locally free module sheaf
vanishes below the rank of the conormal sheaf.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.IsRegularClosedImmersion

end AlgebraicGeometry.IsRegularClosedImmersion
