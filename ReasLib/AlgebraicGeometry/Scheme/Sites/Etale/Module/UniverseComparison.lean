/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.UniverseComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.LiftedStructureSheaf

/-!
# Universe comparison for modules on the small étale site

This module reexports universe lifting for structure sheaves and ringed sites,
including the small étale site. It also exports the ringed-site module comparison
setup, including the equivalence of module categories induced by an isomorphism
of coefficient sheaves on a fixed site.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.Small.ModuleUniverseComparison

end AlgebraicGeometry.Scheme.Etale.Small.ModuleUniverseComparison
