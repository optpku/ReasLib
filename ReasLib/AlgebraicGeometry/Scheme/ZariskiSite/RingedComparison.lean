/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.SheafEquivalence
public import Mathlib.AlgebraicGeometry.Modules.Presheaf

/-!
# Ringed sites and the small Zariski site

This module brings together the comparison between sheaves on the small Zariski
site of a scheme and sheaves on its underlying space, and the ringed-site
formalism for the opens of a ringed space. It also re-exports the interfaces
for underlying morphisms of topoi, sheafification on localized opens sites,
and presheaves of modules.
-/

@[expose] public section

open CategoryTheory
open scoped TopCat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
