/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Dualizing.EtaleLocal

/-!
# Dualizing complexes on algebraic spaces

This module reexports the étale-local framework for dualizing complexes on algebraic spaces.
On an étale scheme chart, the framework compares derived modules on the small étale site
with the pullbacks of dualizing complexes on the chart's Zariski site.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

namespace IsDualizingComplex

end IsDualizingComplex

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
