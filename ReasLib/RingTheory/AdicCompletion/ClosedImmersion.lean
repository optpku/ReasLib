/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.TensorProduct.Quotient
public import ReasLib.RingTheory.AdicCompletion.RingEquiv

/-!
# Closed-immersion base change of adic completions

This file identifies the completion of a quotient-base tensor product with
the corresponding quotient of the complete algebra.
-/

@[expose] public section

noncomputable section

universe u

open TensorProduct

open scoped TensorProduct

namespace IsAdicComplete

end IsAdicComplete

namespace AdicCompletion

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The extension of `Ibar` to `B ⊗[A] (A ⧸ a)` along `includeRight`. -/
def tensorIncludeRightIdeal (B : Type u) [CommRing B] [Algebra A B]
    (a : Ideal A) (Ibar : Ideal (A ⧸ a)) :
    Ideal (B ⊗[A] (A ⧸ a)) :=
  Ibar.map (Algebra.TensorProduct.includeRight :
    (A ⧸ a) →ₐ[A] B ⊗[A] (A ⧸ a)).toRingHom

/-- The `A ⧸ a`-algebra structure on the completion of
`B ⊗[A] (A ⧸ a)` induced by `includeRight`. -/
instance instAlgebra_includeRight (B : Type u) [CommRing B] [Algebra A B]
    (a : Ideal A) (Ibar : Ideal (A ⧸ a)) :
    Algebra (A ⧸ a)
      (AdicCompletion (tensorIncludeRightIdeal B a Ibar : Ideal (B ⊗[A] (A ⧸ a)))
        (B ⊗[A] (A ⧸ a))) :=
  ((algebraMap (B ⊗[A] (A ⧸ a))
      (AdicCompletion (tensorIncludeRightIdeal B a Ibar : Ideal (B ⊗[A] (A ⧸ a)))
        (B ⊗[A] (A ⧸ a)))).comp
    (Algebra.TensorProduct.includeRight :
      (A ⧸ a) →ₐ[A] B ⊗[A] (A ⧸ a)).toRingHom).toAlgebra

end AdicCompletion
