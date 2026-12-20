/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Defs.Induced

/-!
# The classical zero locus with its induced topology

For an ideal in a multivariate polynomial ring over a field `k`,
`MvPolynomial.ClassicalZeroLocus` is the type of common zeros with
coordinates in `k`. It carries the topology induced from the prime
spectrum by sending each point to the kernel of evaluation at that point.
-/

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
