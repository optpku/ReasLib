/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Defs.Induced

/-!
# Restricted power series

Restricted power series over a linearly topologized ring `A` are realized as the inverse limit
of polynomial rings `A ⧸ I` in the variables `σ`, indexed by open ideals `I` of `A`, and equipped
with the inverse-limit topology.
-/

@[expose] public section

universe u v w

noncomputable section

namespace RestrictedPowerSeries

/-- An open ideal of a topological ring, viewed as an index of the inverse system
`I ↦ (A ⧸ I)[σ]`. -/
abbrev OpenIdeal (A : Type v) [CommRing A] [TopologicalSpace A] :=
  { I : Ideal A // IsOpen (I : Set A) }

/-- A family of polynomial reductions is compatible when it is functorial along
inclusions of open ideals. -/
def Compatible {σ : Type u} {A : Type v} [CommRing A] [TopologicalSpace A]
    (f : ∀ I : OpenIdeal A, MvPolynomial σ (A ⧸ I.1)) : Prop :=
  ∀ (I J : OpenIdeal A) (h : I.1 ≤ J.1),
    MvPolynomial.map (Ideal.Quotient.factor h) (f I) = f J

namespace Compatible

variable {σ : Type u} {A : Type v} [CommRing A] [TopologicalSpace A]

end Compatible

end RestrictedPowerSeries

/-- Restricted power series in the variables `σ` over a linearly topologized ring `A`, as the
inverse limit of the discrete polynomial rings `(A ⧸ I)[σ]` over open ideals `I`. For
`σ = Fin r` this is the ring `A{x₁, …, xᵣ}`. -/
def RestrictedPowerSeries (σ : Type u) (A : Type v)
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsLinearTopology A A] :
    Type (max u v) :=
  { f : ∀ I : RestrictedPowerSeries.OpenIdeal A, MvPolynomial σ (A ⧸ I.1) //
    RestrictedPowerSeries.Compatible f }

namespace RestrictedPowerSeries

variable {σ : Type u} {A : Type v}
variable [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsLinearTopology A A]

/-- Inverse-limit topology: the infimum of the discrete topologies on the polynomial
components `(A ⧸ I)[σ]`. -/
instance instTopologicalSpace : TopologicalSpace (RestrictedPowerSeries σ A) :=
  ⨅ I : OpenIdeal A,
    TopologicalSpace.induced (fun f : RestrictedPowerSeries σ A ↦ f.1 I)
      (⊥ : TopologicalSpace (MvPolynomial σ (A ⧸ I.1)))

end RestrictedPowerSeries
