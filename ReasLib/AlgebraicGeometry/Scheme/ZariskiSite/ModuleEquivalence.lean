/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Equivalence
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.RingedComparison

/-!
# Module categories on the Zariski site

This module collects the ringed-site framework for comparing sheaves of modules
on a scheme with sheaves of modules on its small Zariski site. Its imports
provide the setup for comparing the ringed sites and for the equivalences on
module sheaves induced by inverse and direct image along a ringed equivalence.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
