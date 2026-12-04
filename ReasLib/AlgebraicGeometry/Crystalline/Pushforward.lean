/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Pushforward.Evaluation
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Pushforward
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.SiteSized

/-!
# Interfaces for derived crystalline pushforward

This module reexports the evaluation interface for crystalline pushforwards
together with right-derived direct image along morphisms of ringed topoi and
restriction to localized ringed sites. It also provides access to sheaves of
modules with section carriers in the universe of the site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSite RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Crystalline

end AlgebraicGeometry.Scheme.Crystalline
