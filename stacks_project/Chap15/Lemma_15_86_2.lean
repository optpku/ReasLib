/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.BaseChange.Homology
import StacksCheckRecall

/-!
# Lemma 15.86.2

@stack 0FUZ
-/

@[expose] public section

open Algebra
open CategoryTheory
open scoped TensorProduct

universe u

-- Source compatibility note: both canonical tensor-factor algebra structures are required by the
-- pushout map types; they remain local to avoid installing competing global instances.
attribute [local instance] Algebra.TensorProduct.leftAlgebra Algebra.TensorProduct.rightAlgebra

/- Lemma 15.86.2 (1) (0FUZ): for every chosen presentation, the canonical base-change chain
map is an isomorphism on `H⁰` and surjective on `H⁻¹`. -/
@[stacks 0FUZ "(1), presentation-level H1 comparison"]
#check fun {R S R' : Type u} [CommRing R] [CommRing S] [CommRing R']
    [Algebra R S] [Algebra R R'] {ι σ : Type u} (P : Presentation R S ι σ) =>
  (Presentation.naiveCotangentBaseChangeH1Comparison (R' := R') P :
    LinearMap.ker (LinearMap.baseChange (R' ⊗[R] S) P.toExtension.cotangentComplex) →ₗ[R' ⊗[R] S]
      (P.baseChange R').toExtension.H1Cotangent)

/- Lemma 15.86.2 (2) (0FUZ): the canonical comparison for `NL{S⁄R}` is bijective in degree
zero and surjective in degree minus one. -/

section

variable (R S R' : Type u) [CommRing R] [CommRing S] [CommRing R']
variable [Algebra R S] [Algebra R R']

@[stacks 0FUZ "(2), H1 base-change comparison"]
#check (H1Cotangent.baseChangeComparison (R := R) (R' := R') (S := S) :
  R' ⊗[R] S ⊗[S] H1Cotangent R S →ₗ[R' ⊗[R] S]
    H1Cotangent R' (R' ⊗[R] S))

end

end
