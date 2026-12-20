/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Computability.REPred
public import ReasLib.NumberTheory.Hilbert10.PolynomialCodeComputability
public import ReasLib.NumberTheory.Hilbert10.SolvabilityReduction
import ReasLib.NumberTheory.Diophantine.PartialRecursive
import ReasLib.NumberTheory.Hilbert10.NormalForm
import ReasLib.NumberTheory.Hilbert10.RepresentationReduction
import Mathlib.Computability.Halting

/-!
# Many-one completeness of polynomial solvability

The Davis–Putnam–Robinson–Matiyasevich theorem gives a polynomial representation
of each recursively enumerable predicate on the natural numbers. Specializing
the code of the representing polynomial at the input yields a computable
many-one reduction to `NatSolvable`, the predicate that a polynomial code has
a natural-number root. Encoding inputs extends the reduction to any
`Primcodable` type.

Natural and integer polynomial solvability are recursively enumerable and
many-one equivalent, with the reduction to integer solvability using the
four-square theorem. Both problems are therefore many-one complete among
recursively enumerable predicates, and reducing the halting problem to each
gives their undecidability.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 1.3, for the textbook context of Hilbert's tenth problem.
-/

public section

namespace Hilbert10

/-- Every recursively enumerable predicate on `ℕ` many-one reduces to `NatSolvable`.
DPRM and the Diophantine normal form give a representing polynomial fixed for the predicate.
Specializing its code at the input gives the computable reduction. -/
theorem REPred.manyOneReducible_natSolvable {R : ℕ → Prop} (hR : REPred R) :
    R ≤₀ NatSolvable :=
  representsNat_manyOneReducible_natSolvable
    ((dioph_iff_exists_fin_mvPolynomial _).mp (REPred.dioph_nat hR))

/-- Every recursively enumerable predicate on a `Primcodable` type, including an empty type,
many-one reduces to `NatSolvable`. Together with `rePred_natSolvable`, this makes
`NatSolvable` many-one complete among recursively enumerable predicates. -/
theorem natSolvable_re_complete {α : Type*} [Primcodable α] {R : α → Prop} (hR : REPred R) :
    R ≤₀ NatSolvable := by
  let accept : α → Part Unit := fun a => Part.assert (R a) fun _ => Part.some ()
  let run : ℕ → Part Unit := fun n => (Part.ofOption (Encodable.decode n)).bind accept
  have hAccept : Partrec accept := hR
  have hDecode : Partrec fun n => Part.ofOption (Encodable.decode (α := α) n) :=
    Computable.ofOption Computable.decode
  have hRun : Partrec run :=
    hDecode.bind (g := fun _ => accept)
      ((hAccept.comp (Computable.snd : Computable (Prod.snd : ℕ × α → α))).to₂)
  have hEncode : R ≤₀ (fun n => (run n).Dom) := by
    refine ⟨Encodable.encode, Computable.encode, fun a => ?_⟩
    change R a ↔ ((Part.ofOption (Encodable.decode (Encodable.encode a))).bind accept).Dom
    rw [Encodable.encodek, Part.ofOption, Part.bind_some]
    exact ⟨fun h => ⟨h, Part.some_dom ()⟩, fun h => h.1⟩
  exact hEncode.trans (REPred.manyOneReducible_natSolvable hRun.dom_re)

/-- The halting predicate at input zero many-one reduces to natural polynomial solvability. -/
theorem halting_manyOneReducible_natSolvable :
    (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c 0).Dom) ≤₀ NatSolvable :=
  natSolvable_re_complete (ComputablePred.halting_problem_re 0)

/-- Hilbert's tenth problem over the naturals is undecidable. No computable predicate decides
whether a polynomial code has a natural root. -/
theorem not_computablePred_natSolvable : ¬ ComputablePred NatSolvable := fun h =>
  ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible halting_manyOneReducible_natSolvable h)

/-- Integer polynomial solvability is recursively enumerable by its many-one reduction to
natural polynomial solvability. -/
theorem rePred_intSolvable : REPred IntSolvable :=
  REPred.of_manyOneReducible intSolvable_manyOneReducible_natSolvable rePred_natSolvable

/-- Every recursively enumerable predicate on a `Primcodable` type many-one reduces to
`IntSolvable` via the four-square reduction from natural solvability. Together with
`rePred_intSolvable`, this gives many-one completeness for integer solvability. -/
theorem intSolvable_re_complete {α : Type*} [Primcodable α] {R : α → Prop} (hR : REPred R) :
    R ≤₀ IntSolvable :=
  (natSolvable_re_complete hR).trans natSolvable_manyOneReducible_intSolvable

/-- The halting predicate at input zero many-one reduces to integer polynomial solvability. -/
theorem halting_manyOneReducible_intSolvable :
    (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c 0).Dom) ≤₀ IntSolvable :=
  intSolvable_re_complete (ComputablePred.halting_problem_re 0)

/-- Hilbert's tenth problem over the integers is undecidable. No computable predicate decides
whether a polynomial code has an integer root. -/
theorem not_computablePred_intSolvable : ¬ ComputablePred IntSolvable := fun h =>
  ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible halting_manyOneReducible_intSolvable h)

end Hilbert10
