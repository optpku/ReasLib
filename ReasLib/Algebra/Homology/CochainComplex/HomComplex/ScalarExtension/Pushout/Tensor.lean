/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.ScalarExtension.Pushout
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hom complexes after tensor-product base change

This leaf specializes the support and relative-flatness API to
`A' = A ⊗[R] R'`.  It uses the shared scoped right tensor-algebra owner, so downstream users do not
need to install an ambient global instance merely to state the canonical base-change conclusions.
@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u

open scoped TensorProduct Algebra.TensorProduct.Right

namespace CochainComplex.HomComplex.Pushout.Tensor

variable {R A R' : Type u}
variable [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R']

/- Proof strategy: specialize `CochainComplex.HomComplex.ScalarExtension.plus` to
`algebraMap A (A ⊗[R] R')`. -/

/- Proof strategy: specialize the generic pushout flatness theorem and discharge the canonical
pushout instance with `Algebra.TensorProduct.Right`. -/

end CochainComplex.HomComplex.Pushout.Tensor
