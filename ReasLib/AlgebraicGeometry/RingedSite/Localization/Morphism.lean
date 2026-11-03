/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.LocallySmall
public import ReasLib.AlgebraicGeometry.RingedSite.Localization
public import ReasLib.CategoryTheory.Sites.Over.MorphismOfSites
public import ReasLib.CategoryTheory.Sites.Over.Pushforward
import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphisms between localized ringed sites

This module owns the morphism on slice ringed sites induced by a morphism of ringed sites.  The
base functor, the structure-sheaf map, and their comparison API live here so later constructions
can use localization without importing a chapter facade.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uX vX uY vY t w z

namespace RingedSite.Hom

end RingedSite.Hom
