/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DedekindDifferent.Comparison
public import ReasLib.RingTheory.DedekindDifferent.Ideal

/-!
# Imports for trace and the Dedekind different

This module re-exports the trace-dual description of the Dedekind different and
the relative dualizing module with its trace element setup. It also exports the
integrality and tensor product setup used when the algebra becomes étale over
the total ring of fractions.
-/

@[expose] public section

noncomputable section

open scoped Algebra.DualModule Algebra.TensorProduct.Right TensorProduct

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
