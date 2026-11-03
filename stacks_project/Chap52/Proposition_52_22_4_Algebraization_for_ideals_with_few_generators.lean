/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Algebraization.FewGenerators
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

/- Proposition 52.22.4 (Algebraization for ideals with few generators) (1):
the generator-bound extension criterion is owned by the reusable algebraization API. -/

/- Proposition 52.22.4 (Algebraization for ideals with few generators) (2):
the complete-ring consequence is owned by the reusable algebraization API. -/

end AlgebraicGeometry.Scheme.CoherentFormalModules
