/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.HodgeCup
public import ReasLib.Topology.Sheaf.Cohomology.ClosedEmbedding

/-!
# Imports for differential compatibility of de Rham Gysin maps

This module collects the Gysin cohomology and Hodge cup product setting.
It also re-exports the sheaf cohomology comparison for direct image under
a closed embedding, which identifies cohomology on the closed subspace
with cohomology of the pushed-forward sheaf.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open SheafOfModules.RingedSite.ExteriorPower
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

variable {X S : Scheme.{u}}

namespace Gysin

variable {Z : Scheme.{u}}

end Gysin
end AlgebraicGeometry.Scheme.DeRham

end
