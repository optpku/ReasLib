/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.HodgeCup
public import ReasLib.Topology.Sheaf.Cohomology.ClosedEmbedding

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
