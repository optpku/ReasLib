/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Jacobson-radical denominators in common fraction fields

This leaf records a finite-family denominator choice whose inverses lie in the
Jacobson radicals of one-dimensional semilocal domains sharing a fraction
field.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace FractionRing.Jacobson

variable {A : Type u} [CommRing A] [IsDomain A]
variable {K : Type v} [Field K] [Algebra A K]
variable {ι : Type w}
variable {B : ι → Type w}
variable [hComm : ∀ i, CommRing (B i)] [hDomain : ∀ i, IsDomain (B i)]
variable [hAlgebra : ∀ i, Algebra (B i) K]

include hComm hDomain hAlgebra

end FractionRing.Jacobson
