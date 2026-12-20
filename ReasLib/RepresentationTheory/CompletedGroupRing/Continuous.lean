/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RepresentationTheory.CompletedGroupRing.Basic

/-!
# Maps on quotient stages of completed group rings

A continuous group isomorphism pulls an open normal subgroup of the target back
to an open normal subgroup of the source. The isomorphism then induces a
homomorphism between the corresponding quotient groups. This module also
constructs the induced ring homomorphism between their group algebras over
a fixed coefficient ring.
-/

@[expose] public section
open CategoryTheory
open scoped MonoidAlgebra
noncomputable section
universe r v w m

namespace completedGroupRing
variable (Λ : Type r) [Ring Λ]
variable {G : Type v} {H : Type w}
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable (e : G ≃* H) (he : Continuous e)

/-- The actual induced map on the corresponding group quotients. -/
def quotientMap (N : OpenNormalSubgroup H) :
    G ⧸ (N.comap e.toMonoidHom he).toSubgroup →* H ⧸ N.toSubgroup :=
  QuotientGroup.map (N.comap e.toMonoidHom he).toSubgroup N.toSubgroup e.toMonoidHom
    (by intro x hx; exact hx)

/-- Map the actual finite-stage group-algebra coefficients along the quotient map. -/
def stageMap (N : OpenNormalSubgroup H) :
    MonoidAlgebra Λ (G ⧸ (N.comap e.toMonoidHom he).toSubgroup) →+*
      MonoidAlgebra Λ (H ⧸ N.toSubgroup) :=
  MonoidAlgebra.mapDomainRingHom Λ (quotientMap e he N)

variable (heinv : Continuous e.symm)

end completedGroupRing
