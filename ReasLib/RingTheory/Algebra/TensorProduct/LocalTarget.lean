/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.Local.AtPrime

/-!
# Tensor Products with a Local Target

This leaf packages the prime of a tensor product selected by two maps into a
common local target.  The underlying tensor map is Mathlib's
`Algebra.TensorProduct.productMap`; the additions here are the local-target
point, its contractions, and its explicitly controlled localization map.

@stack 08HU
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

namespace Algebra.TensorProduct.LocalTarget

variable {R : Type u} {A : Type v} {B : Type w} {T : Type x}

section Local

variable [CommSemiring R] [CommSemiring A] [CommSemiring B] [CommSemiring T]
variable [Algebra R A] [Algebra R B] [Algebra R T]
variable [IsLocalRing T]

/-- The prime of `A ⊗[R] B` obtained by pulling the closed point of
the local target `T` back along `Algebra.TensorProduct.productMap`. -/
@[stacks 08HU "local-target prime of a tensor product"]
def tensorPrime (f : A →ₐ[R] T) (g : B →ₐ[R] T) : PrimeSpectrum (A ⊗[R] B) :=
  PrimeSpectrum.comap (Algebra.TensorProduct.productMap f g).toRingHom
    (IsLocalRing.closedPoint T)

end Local

end Algebra.TensorProduct.LocalTarget
