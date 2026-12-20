/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Submonoid.BigOperators

/-!
# Minimal sequences of relator conjugates

An `R`-conjugate sequence is a finite list in which each element is conjugate
to a relator in `R`. Its ordered product lies in the normal closure of `R`.
The sequence is minimal if every shorter `R`-conjugate sequence has a
different product.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory* (1977), Chapter 5.
-/

public section

set_option autoImplicit false

universe u

open Group Subgroup

variable {F : Type u} [Group F]

/-- A list is an `R`-conjugate sequence when each of its terms is conjugate to an element of `R`. -/
@[expose] def IsRelatorConjugateSequence (R : Set F) (cs : List F) : Prop :=
  ∀ c ∈ cs, c ∈ conjugatesOfSet R

/-- A sequence of conjugates of elements of `R` is a minimal `R`-sequence when its ordered
product cannot be expressed as the product of a shorter sequence of conjugates of elements
of `R`. -/
@[expose] def IsMinimalRelatorSequence (R : Set F) (cs : List F) : Prop :=
  IsRelatorConjugateSequence R cs ∧
    ∀ ds : List F, ds.length < cs.length → IsRelatorConjugateSequence R ds → ds.prod ≠ cs.prod

/-- The ordered product of an `R`-conjugate sequence lies in the normal closure of `R`,
since every factor belongs to that subgroup. -/
theorem IsRelatorConjugateSequence.prod_mem_normalClosure
    {R : Set F} {cs : List F} (hcs : IsRelatorConjugateSequence R cs) :
    cs.prod ∈ normalClosure R :=
  list_prod_mem (S := normalClosure R) fun c hc =>
    Subgroup.conjugatesOfSet_subset_normalClosure (hcs c hc)

/-- A shorter `R`-conjugate sequence has a different ordered product from a minimal
`R`-sequence. -/
theorem IsMinimalRelatorSequence.prod_ne_of_shorter
    {R : Set F} {cs ds : List F} (hcs : IsMinimalRelatorSequence R cs)
    (hshort : ds.length < cs.length) (hds : IsRelatorConjugateSequence R ds) :
    ds.prod ≠ cs.prod :=
  hcs.2 ds hshort hds

end
