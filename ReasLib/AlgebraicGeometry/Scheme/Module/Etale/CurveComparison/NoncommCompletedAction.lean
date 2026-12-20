/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompactTensor
public import ReasLib.RepresentationTheory.CompletedGroupRing.Basic

/-!
# Underlying additive group for the completed group ring action

For a compact representation over a finite ring, `Carrier` names the
underlying type and equips it with the representation's additive group
structure. This gives a separate carrier on which to put scalars from the
completed group ring.
-/

@[expose] public section
open CategoryTheory
noncomputable section
universe u

namespace NoncommCompletedAction
variable (R G : Type u) [Ring R] [Finite R]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : NoncommCompactRepresentation.Cat R G)
open NoncommCompactTensor

variable [CompactSpace G]

/-- Keep the completed-module carrier separate from its original R-module instance. -/
def Carrier := M.obj.V.toModule

instance carrier_addCommGroup : AddCommGroup (Carrier R G M) :=
  inferInstanceAs (AddCommGroup M.obj.V.toModule)

variable {M}

end NoncommCompletedAction
