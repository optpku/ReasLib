/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RepresentationTheory.CompletedGroupRing.Continuous
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteFieldCompletedTransport
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Transport for completed group rings

Re-exports the maps on open normal quotients and their group algebras induced by
a continuous group isomorphism. The finite-field transport setup brings together
completed group rings, the profinite description of the absolute Galois group,
and geometric cyclotomic coefficients. Exact change of rings for modules is
also available through the Mathlib import.
-/

@[expose] public section
open CategoryTheory
noncomputable section
universe r v w m

namespace NoncommCompletedTransport
variable (R : Type r) [Ring R]
variable {G : Type v} {H : Type w}
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable (e : G ≃* H) (he : Continuous e) (heinv : Continuous e.symm)

section Coefficients
variable {S : Type r} [Ring S]

end Coefficients

end NoncommCompletedTransport

namespace NoncommFiniteFieldTransport
universe u
variable (k : Type u) [Field k] [Finite k]
variable (R : Type (u + 1)) [Ring R]

end NoncommFiniteFieldTransport
