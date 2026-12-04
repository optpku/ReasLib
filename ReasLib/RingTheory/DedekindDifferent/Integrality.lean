/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.RingTheory.DedekindDifferent.TraceDual
public import ReasLib.RingTheory.Normal.Ring

/-!
# Imports for integrality and the Dedekind different

This module re-exports the different and its trace pairing description, together
with the normal ring API for integral closedness in the total ring of fractions.
It also exports the right-factor algebra structure on tensor products and the
étale algebra API for studying finite algebras after inverting non-zero-divisors
in the base ring.
-/

@[expose] public section

open scoped Algebra.TensorProduct.Right TensorProduct

universe u v

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
variable [h_noetherian : IsNoetherianRing A] [h_finite : Module.Finite A B]
variable
  (h_regular : ∀ a ∈ nonZeroDivisors A,
    algebraMap A B a ∈ nonZeroDivisors B)
variable
  [h_etale : Algebra.Etale (FractionRing A) (B ⊗[A] FractionRing A)]

include h_noetherian h_finite h_regular h_etale

