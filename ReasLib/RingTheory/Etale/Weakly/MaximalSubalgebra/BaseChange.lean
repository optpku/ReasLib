/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Pi
public import ReasLib.RingTheory.Etale.Weakly.MaximalSubalgebra
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change of the maximal weakly etale subalgebra

The maximal weakly etale subalgebra commutes with extension of the base field.  The ambient tensor
map and its codomain restriction are exposed explicitly; only their laws and bijectivity are proof
obligations.

@stack 0CKU
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Subalgebra.maximalWeaklyEtale

variable {K : Type u} [Field K]
variable {L : Type v} [Field L] [Algebra K L]
variable {A : Type w} [CommRing A] [Algebra K A]

-- Local instance justification (instance diamond): view both tensor products as algebras over
-- their right-hand field factor only in this base-change leaf.
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The underlying ring homomorphism obtained by tensoring the inclusion
`maximalWeaklyEtale K A -> A` with `L`. -/
@[stacks 0CKU "ambient base-change ring homomorphism"]
def baseChangeRingHom :
    (Subalgebra.maximalWeaklyEtale K A ⊗[K] L) →+* (A ⊗[K] L) :=
  (Algebra.TensorProduct.map (Subalgebra.maximalWeaklyEtale K A).val
    (AlgHom.id K L)).toRingHom

end Subalgebra.maximalWeaklyEtale
