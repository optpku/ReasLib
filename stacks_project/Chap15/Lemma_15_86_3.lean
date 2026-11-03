/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.BaseChange.Pushout
import StacksCheckRecall

/-!
# Lemma 15.86.3

@stack 0FJU
-/

@[expose] public section

open Algebra
open CategoryTheory ComplexShape
open scoped DerivedTensorWithAlgebra NaiveCotangent TensorProduct

universe u

-- Source compatibility note: the pushout carries two canonical algebra structures.  They are
-- selected only in this facade so the explicit map types elaborate without a global diamond.
attribute [local instance] Algebra.TensorProduct.leftAlgebra Algebra.TensorProduct.rightAlgebra

section

variable (A A' B : Type u) [CommRing A] [CommRing A'] [CommRing B]
variable [Algebra A A'] [Algebra A B]

/- The canonical pushout comparison is owned at the chain, cochain, and derived-category levels. -/
/- Lemma 15.86.3 (1) (0FJU): if `B` is flat over `A`, the canonical underived pushout
comparison is an isomorphism. -/
variable [Module.Flat A B]

/- Lemma 15.86.3 (2) (0FJU): with Tor-amplitude in `[-1, 0]`, the canonical derived pushout
comparison is also an isomorphism. -/


end

end
