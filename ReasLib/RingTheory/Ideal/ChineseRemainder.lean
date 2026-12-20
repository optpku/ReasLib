/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/Ideal/Operations.lean
  StacksCore/RingTheory/Ideal/Quotient/Operations.lean
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
import ReasLib.Tactic.StacksAttribute

/-! # The Chinese remainder theorem for a product of ideals
-/

add_to_stacks 00DT "(1)" Ideal.prod_eq_iInf_of_pairwise_isCoprime
add_to_stacks 00DT "(2)" Ideal.isCoprime_of_isMaximal
add_to_stacks 00DT "(2)" Ideal.IsMaximal.coprime_of_ne
add_to_stacks 00DT "(1)" Ideal.quotientInfRingEquivPiQuotient

@[expose] public section

universe u v

namespace Ideal.ChineseRemainder

open Function
open Ideal
open scoped BigOperators

variable {R : Type u} [CommRing R]
variable {ι : Type v} [Fintype ι]

/-- Quotienting by the product of a finite pairwise-comaximal family of ideals
is equivalent to the product of its quotients. -/
@[stacks 00DT "finite Chinese remainder quotient equivalence"]
noncomputable def quotientProdEquiv (I : ι → Ideal R)
    (hI : Pairwise (IsCoprime on I)) :
    R ⧸ ∏ i, I i ≃+* ∀ i, R ⧸ I i :=
  (Ideal.quotEquivOfEq
      (Eq.trans
        (Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := (Finset.univ : Finset ι))
          (fun _ _ _ _ hij => hI hij))
        ((Finset.inf_eq_iInf (Finset.univ : Finset ι) I).symm.trans
          (Finset.inf_univ_eq_iInf I)))).trans
    (Ideal.quotientInfRingEquivPiQuotient I hI)

end Ideal.ChineseRemainder
