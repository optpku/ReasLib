/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import ReasLib.Algebra.Category.CommAlgCat.Local
public import ReasLib.RingTheory.Flat.Locus.BaseChange

/-!
# The local-algebra flattening functor

This module defines the subterminal functor on local algebras that records the closed-point
flatness condition after tensor-product base change.
-/

@[expose] public section

open CategoryTheory PrimeSpectrum
open scoped TensorProduct

noncomputable section

universe u v w

namespace LocalAlgCat.Flattening

variable (A : Type u) (B : Type v) (M : Type w)
variable [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
variable [Algebra A B] [IsLocalHom (algebraMap A B)]
variable [AddCommGroup M] [Module B M]

-- Local instance justification (instance diamond): the target-side algebra structure on `B ⊗[A] T` competes with the left scalar path.
attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace IsFlatAtClosedPoint

end IsFlatAtClosedPoint

end LocalAlgCat.Flattening
