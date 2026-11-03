/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Defs.Induced

@[expose] public section

universe u v

noncomputable section

namespace MvPolynomial

variable {k : Type u} {σ : Type v} [Field k]

/-- The classical zero locus of an ideal, equipped with the topology induced by
its evaluation points in the prime spectrum of the polynomial ring. -/
abbrev ClassicalZeroLocus (I : Ideal (MvPolynomial σ k)) :=
  WithTopology (MvPolynomial.zeroLocus k I)
    (TopologicalSpace.induced
      (fun x : MvPolynomial.zeroLocus k I =>
        MvPolynomial.pointToPoint (k := k) (K := k) x.1)
      inferInstance)

namespace ClassicalZeroLocus

end ClassicalZeroLocus

end MvPolynomial
