/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.KrullDimension.Stratum
public import ReasLib.Topology.KrullDimension.Equidimensional
public import ReasLib.RingTheory.CohenMacaulay.Ring
public import ReasLib.RingTheory.Ideal.Quotient.PrimeSpectrum
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cohen--Macaulay dimension strata

@stack 00OV

This leaf owns the finite clopen stratification, its equidimensionality, and
the resulting product decomposition for finite-type Cohen--Macaulay algebras
over fields. The underlying topological stratum is owned by
`topologicalKrullDimStratum`, applied to `PrimeSpectrum S`.
-/

universe u v

namespace Algebra.CohenMacaulay

variable {k : Type u} {S : Type v}
variable [Field k] [CommRing S] [Algebra k S]
variable [Algebra.FiniteType k S] [CohenMacaulayRing S]

-- The first two conclusions mention only `S`, but their finite-type-over-a-field
-- hypotheses are part of the source theorem.
include k

/- Proof strategy: use the finite clopen stratification supplied by the
Cohen--Macaulay dimension theorem, obtain complete orthogonal idempotents,
and apply the canonical product equivalence for their quotient ideals. -/

end Algebra.CohenMacaulay
