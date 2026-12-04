/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.RingTheory.DedekindDifferent.TraceDifferent

/-!
# Affine ideal sheaves and the trace different

This module re-exports the construction of an ideal sheaf on `Spec A` from an ideal
of the coordinate ring `A`, using the canonical identification of `A` with the
global sections. It also exposes the algebraic API for the different and its
comparison with the relative dualizing module.
-/

@[expose] public section

open AlgebraicGeometry
open scoped Algebra.DualModule Algebra.TensorProduct.Right TensorProduct

noncomputable section

universe u

namespace Algebra.RelativeDualizingModule

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable [h_noetherian : IsNoetherianRing A] [h_finite : Module.Finite A B]
variable
  (h_regular : ∀ a ∈ nonZeroDivisors A,
    algebraMap A B a ∈ nonZeroDivisors B)
variable
  [h_etale : Algebra.Etale (FractionRing A) (B ⊗[A] FractionRing A)]

include h_noetherian h_finite h_regular h_etale

end Algebra.RelativeDualizingModule
