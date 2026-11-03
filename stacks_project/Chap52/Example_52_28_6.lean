/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Algebraization.AmpleExistence
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

/- Example 52.28.6 (1): for a proper variety over a field, an ample invertible
module with a section and a coherent formal module with finite locally free stages,
Cohen--Macaulayness and dimension three imply that the formal module is a coherent
completion. -/

/- Example 52.28.6 (2): for a proper variety of dimension at least three over a
field satisfying `(S₃)`, every coherent formal module with finite locally free
stages along an ample Cartier divisor is a coherent completion. -/

/- Example 52.28.6 (3): whenever a coherent module presents the formal module
as its completion, that module is finite locally free on some open neighborhood of
the divisor. -/

end AlgebraicGeometry.Scheme.CoherentFormalModules
