/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import ReasLib.Algebra.Module.RelativeDualizing
public import ReasLib.Algebra.Module.RelativeDualizing.TraceElement
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.RingTheory.DedekindDifferent.Integrality
public import ReasLib.RingTheory.DedekindDifferent.TraceDual

/-!
# Imports for comparing the Dedekind different and relative duality

This module collects the relative dualizing module and trace element imports
alongside the Dedekind different and its trace-dual description. It also exports
the right-factor algebra structure on tensor products and the étale algebra
setup used after extending scalars to the total ring of fractions.
-/

@[expose] public section

open scoped Algebra.DualModule TensorProduct Algebra.TensorProduct.Right

universe u v

namespace Algebra.RelativeDualizingModule

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]

section ComparisonBijective

variable {A B}
variable [h_noetherian : IsNoetherianRing A] [h_finite : Module.Finite A B]
variable
  (h_regular : ∀ a ∈ nonZeroDivisors A,
    algebraMap A B a ∈ nonZeroDivisors B)
variable
  [h_etale : Algebra.Etale (FractionRing A) (B ⊗[A] FractionRing A)]

include h_noetherian h_finite h_regular h_etale

end ComparisonBijective

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable [h_noetherian_A : IsNoetherianRing A] [h_noetherian_B : IsNoetherianRing B]
variable [h_finite : Module.Finite A B] [h_flat : Module.Flat A B]
variable (h_regular : ∀ a ∈ nonZeroDivisors A,
  algebraMap A B a ∈ nonZeroDivisors B)
variable [h_etale : Algebra.Etale (FractionRing A) (B ⊗[A] FractionRing A)]

include h_noetherian_A h_noetherian_B h_finite h_flat h_regular h_etale

end Algebra.RelativeDualizingModule
