/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.RingTheory.DedekindDifferent.Ideal

/-!
# Affine ideal sheaves and the Dedekind different

This module re-exports the construction that transports an ideal of a
ring to ideal sheaf data on its spectrum, together with the ring-level
Dedekind different interface for relative dualizing modules of finite
flat algebras.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry
open scoped Algebra.TensorProduct.Right TensorProduct

universe u

namespace Algebra.RelativeDualizingModule

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [h_noetherian : IsNoetherianRing A] [h_noetherian_B : IsNoetherianRing B]
variable [h_finite : Module.Finite A B] [h_flat : Module.Flat A B]
variable (h_regular : ∀ a ∈ nonZeroDivisors A,
  algebraMap A B a ∈ nonZeroDivisors B)
variable [h_etale : Algebra.Etale (FractionRing A) (B ⊗[A] FractionRing A)]

include h_noetherian h_noetherian_B h_finite h_flat h_regular h_etale

end Algebra.RelativeDualizingModule
