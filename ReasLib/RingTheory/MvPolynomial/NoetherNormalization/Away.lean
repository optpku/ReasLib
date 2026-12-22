/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.RingTheory.DedekindDomain.Basic
public import ReasLib.RingTheory.LocalRing.ResidueField.Transcendence
public import ReasLib.Topology.KrullDimension.Equidimensional
public import ReasLib.Topology.KrullDimension.Local

@[expose] public section

/-!
# Local Noether normalization on a basic open

@stack 00OZ

The witness retains the basic-open element, the number of variables, and the
finite injective polynomial map as concrete data.
-/

open TopologicalSpace Topology

universe u v

namespace MvPolynomial.NoetherNormalization.Away

variable {k : Type u} {S : Type v} [Field k] [CommRing S] [Algebra k S]

/-- A witness that `Localization.Away g` realizes the local dimension at `x`
and admits a finite injective polynomial normalization by `d` variables. -/
@[stacks 00OZ "local Noether normalization witness"]
structure IsAtPoint
    (x : PrimeSpectrum S) (g : S) (d : ℕ)
    (f : MvPolynomial (Fin d) k →ₐ[k] Localization.Away g) : Prop where
  not_mem_asIdeal : g ∉ x.asIdeal
  ringKrullDim_eq : ringKrullDim (Localization.Away g) = d
  topologicalKrullDimAt_eq : topologicalKrullDimAt x = d
  injective : Function.Injective f
  finite : AlgHom.Finite f

end MvPolynomial.NoetherNormalization.Away
