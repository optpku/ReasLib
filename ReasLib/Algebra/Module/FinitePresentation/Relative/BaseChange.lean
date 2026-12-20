/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.FinitePresentation
public import ReasLib.Algebra.Module.FinitePresentation.Relative
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Transitivity and base change for relative finite presentation
-/

universe u v w x

open scoped TensorProduct

-- Local instance justification (instance diamond): select the right tensor-factor algebra only
-- for the source-facing base-change orientation in this leaf.
attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace Algebra.TensorProduct

variable {R : Type u} {P : Type v} {A : Type w} {R' : Type x}
variable [CommRing R] [CommRing P] [CommRing A] [CommRing R']
variable [Algebra R P] [Algebra R A] [Algebra R R']

/-- The canonical `R'`-algebra map obtained by base changing an `R`-algebra map on the left
tensor factor. -/
@[stacks 065B "base-changed algebra map"]
noncomputable def baseChangeLeftMap (α : P →ₐ[R] A) :
    (P ⊗[R] R') →ₐ[R'] (A ⊗[R] R') :=
  (Algebra.TensorProduct.commRight R R' A).toAlgHom.comp
    ((Algebra.TensorProduct.lTensor R' α).comp
      (Algebra.TensorProduct.commRight R R' P).symm.toAlgHom)

/- Proof strategy: unfold `baseChangeLeftMap` and simplify the two `commRight` maps and
`Algebra.TensorProduct.lTensor` on the pure tensor `p ⊗ₜ[R] r`. -/

/- Proof strategy: use tensor-product induction on the target, choose preimages of the left
factors with `hα`, and rewrite pure tensors with `baseChangeLeftMap_tmul`; preserve sums and
scalar multiples through the `AlgHom` structure. -/

end Algebra.TensorProduct

namespace Module.FinitePresentationRelativeTo

/- Proof strategy: choose a finite polynomial presentation of `A` over `R` from
`Algebra.FinitePresentation R A`, combine it with a witness presentation of `B` over `A`, and
transport the finite-presentation-along condition across the resulting finite polynomial
presentation of `B` over `R` using the presentation-independence API. -/

/- Proof strategy: choose a polynomial-presentation witness for `hM`, base change its module
presentation along `A → A'`, and use finite presentation of `A'` over `A` together with
`Module.FinitePresentation.trans` to package a relative presentation over `R`. -/

/- Proof strategy: base change the polynomial-presentation witness for `hM` from `R` to `R'`;
use `baseChangeLeftMap_surjective` for the new presentation map and the standard tensor-product
finite-presentation instance for the module, then identify the resulting scalar extension with
`(A ⊗[R] R') ⊗[A] M`. -/

end Module.FinitePresentationRelativeTo
