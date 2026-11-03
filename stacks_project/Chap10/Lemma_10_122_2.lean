/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.KrullDimension.FiniteType.Local
public import ReasLib.AlgebraicGeometry.PrimeSpectrum.Notation
import StacksCheckRecall

/-!
# Isolated points in fibres

@stack 00PK

The fibre spectrum and residue-field algebra are canonical `PrimeSpectrum` /
`Ideal.ResidueField` constructions.  The numbered entry retains the ambient
basic-open clause as a source-facing bridge.
-/

@[expose] public section

universe u v

open PrimeSpectrum
open TopologicalSpace
open scoped PrimeSpectrum

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable [Algebra.FiniteType R S]

-- Local declaration justification (source-local instance): the residue-field action is chosen for
-- this specific fiber point; registering it globally would create competing scalar structures.
noncomputable local instance fiberPrimeResidueFieldAlgebra
    (p : PrimeSpectrum R) (qbar : PrimeSpectrum (p.asIdeal.Fiber S)) :
  Algebra p.asIdeal.ResidueField qbar.asIdeal.ResidueField :=
  Ideal.ResidueField.algebraOfLiesOver p.asIdeal qbar.asIdeal

/-! Canonical fibre owners used by the source-facing bridge. -/

@[stacks 00PK "fiber-prime equivalence"]
#check @PrimeSpectrum.preimageEquivFiber

@[stacks 00PK "fiber-prime homeomorphism"]
#check @PrimeSpectrum.preimageHomeomorphFiber

@[stacks 00PK "quasi-finiteness under base change"]
#check @Algebra.QuasiFiniteAt.baseChange

end
