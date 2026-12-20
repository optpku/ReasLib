/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteTensorAction
public import ReasLib.RepresentationTheory.CompletedGroupRing.Basic

/-!
# Completed group ring action on finite quotients

For a compact representation over a finite commutative ring, the quotient by an
open invariant submodule carries an action through a finite quotient of the
group. The map `CompactRepresentation.finiteCompletedAction` projects the
completed group ring to the group algebra indexed by the kernel of that finite
action and then acts on the quotient module.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open scoped MonoidAlgebra TensorProduct

noncomputable section

universe u

namespace CompactRepresentation

variable (Λ G : Type u) [CommRing Λ] [Finite Λ]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- The actual completed-ring action at each finite continuous quotient uses
its actual finite action kernel, never a kernel of an infinite discrete action. -/
def finiteCompletedAction (M : Cat Λ G) (U : OpenInvariantSubmodule Λ G M) :
    completedGroupRing Λ G →+* Module.End Λ (OpenInvariantSubmodule.quotient U) :=
  (OpenInvariantSubmodule.groupAlgebraAction U).toRingHom.comp
    (completedGroupRing.π Λ G (OpenInvariantSubmodule.normalKernel U))

end CompactRepresentation
