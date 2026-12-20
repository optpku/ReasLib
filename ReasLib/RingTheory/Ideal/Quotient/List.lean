/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Quotients by a List of Generators

This leaf packages the canonical comparison between quotienting first by the
head of a list and then by the mapped tail, and quotienting once by the whole
list.  It is independent of local, Noetherian, and regular-sequence
hypotheses.
-/

universe u v

namespace Ideal.Quotient.List

section Ring

variable {A : Type u} [CommRing A]

/-- Tag `02IE`: quotienting by a list may be performed by first quotienting
by its head and then by its mapped tail. -/
@[stacks 02IE "list head quotient comparison"]
noncomputable def consRingEquiv (r : A) (rs : List A) :
    ((A ⧸ Ideal.span ({r} : Set A)) ⧸
      Ideal.ofList (rs.map (Ideal.Quotient.mk (Ideal.span ({r} : Set A))))) ≃+*
      A ⧸ Ideal.ofList (r :: rs) :=
  (Ideal.quotEquivOfEq
      (Ideal.map_ofList (Ideal.Quotient.mk (Ideal.span ({r} : Set A))) rs).symm).trans
    ((DoubleQuot.quotQuotEquivQuotSup (Ideal.span ({r} : Set A)) (Ideal.ofList rs)).trans
      (Ideal.quotEquivOfEq (Ideal.ofList_cons r rs).symm))

/-- Tag `02IE`: quotienting by a list prefix and then by its mapped suffix is
canonically the same as quotienting once by the appended list. -/
@[stacks 02IE "appended-list quotient comparison"]
noncomputable def appendRingEquiv (ys zs : List A) :
    ((A ⧸ Ideal.ofList ys) ⧸
      Ideal.ofList (zs.map (Ideal.Quotient.mk (Ideal.ofList ys)))) ≃+*
      A ⧸ Ideal.ofList (ys ++ zs) :=
  (Ideal.quotEquivOfEq
      (Ideal.map_ofList (Ideal.Quotient.mk (Ideal.ofList ys)) zs).symm).trans
    ((DoubleQuot.quotQuotEquivQuotSup (Ideal.ofList ys) (Ideal.ofList zs)).trans
      (Ideal.quotEquivOfEq (Ideal.ofList_append ys zs).symm))

end Ring

section Algebra

variable {R : Type u} {A : Type v} [CommSemiring R] [CommRing A] [Algebra R A]

/-- Tag `02IE`: the list head-quotient comparison is canonical as an
`R`-algebra equivalence. -/
@[stacks 02IE "algebra list head quotient comparison"]
noncomputable def consAlgEquiv (r : A) (rs : List A) :
    ((A ⧸ Ideal.span ({r} : Set A)) ⧸
      Ideal.ofList (rs.map (Ideal.Quotient.mk (Ideal.span ({r} : Set A))))) ≃ₐ[R]
      A ⧸ Ideal.ofList (r :: rs) :=
  (Ideal.quotientEquivAlgOfEq R
      (Ideal.map_ofList (Ideal.Quotient.mk (Ideal.span ({r} : Set A))) rs).symm).trans
    ((DoubleQuot.quotQuotEquivQuotSupₐ R (Ideal.span ({r} : Set A)) (Ideal.ofList rs)).trans
      (Ideal.quotientEquivAlgOfEq R (Ideal.ofList_cons r rs).symm))

/-- Tag `02IE`: the appended-list quotient comparison is canonical as an
`R`-algebra equivalence. -/
@[stacks 02IE "algebra appended-list quotient comparison"]
noncomputable def appendAlgEquiv (ys zs : List A) :
    ((A ⧸ Ideal.ofList ys) ⧸
      Ideal.ofList (zs.map (Ideal.Quotient.mk (Ideal.ofList ys)))) ≃ₐ[R]
      A ⧸ Ideal.ofList (ys ++ zs) :=
  (Ideal.quotientEquivAlgOfEq R
      (Ideal.map_ofList (Ideal.Quotient.mk (Ideal.ofList ys)) zs).symm).trans
    ((DoubleQuot.quotQuotEquivQuotSupₐ R (Ideal.ofList ys) (Ideal.ofList zs)).trans
      (Ideal.quotientEquivAlgOfEq R (Ideal.ofList_append ys zs).symm))

end Algebra

end Ideal.Quotient.List
