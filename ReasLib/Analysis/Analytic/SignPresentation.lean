/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Basic.Sign.Defs

/-!
# Finite analytic sign presentations

A predicate has an analytic sign presentation at a center when membership
is determined by the signs of finitely many real-valued tests analytic at
that center. A predicate on a single sign has a singleton presentation,
and combining finitely many presented predicates uses the union of their tests.

Evaluating a multivariate polynomial on analytic coordinates gives another
analytic function and hence another available sign test.
-/

public section

open scoped BigOperators Topology

/-- Membership is determined by the signs of finitely many
functions analytic at the specified center. -/
@[expose] def HasAnalyticSignPresentationAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (center : E) (P : E → Prop) : Prop :=
  ∃ tests : Finset (E → ℝ), (∀ g ∈ tests, AnalyticAt ℝ g center) ∧
    ∀ ⦃x y⦄, (∀ g ∈ tests, SignType.sign (g x) = SignType.sign (g y)) → (P x ↔ P y)

/-- Any predicate on the sign of one analytic function has a
singleton sign presentation. -/
lemma HasAnalyticSignPresentationAt.single {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {center : E} {g : E → ℝ} (hg : AnalyticAt ℝ g center)
    (P : SignType → Prop) :
    HasAnalyticSignPresentationAt center (fun x ↦ P (SignType.sign (g x))) := by
  -- The only required sign is that of `g`.
  classical
  refine ⟨{g}, ?_, ?_⟩
  · intro f hf
    rwa [Finset.mem_singleton.mp hf]
  · intro x y hxy
    exact Iff.of_eq (congrArg P (hxy g (Finset.mem_singleton_self g)))

/-- A Boolean combination of a finite family of analytic sign
presentations again has an analytic sign presentation. -/
lemma HasAnalyticSignPresentationAt.combine {E I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite I] {center : E} {P : I → E → Prop}
    (hP : ∀ i, HasAnalyticSignPresentationAt center (P i)) (Q : (I → Prop) → Prop) :
    HasAnalyticSignPresentationAt center (fun x ↦ Q (fun i ↦ P i x)) := by
  classical
  -- Collect the test families; matching signs identify the input predicates to `Q`.
  choose tests hAnalytic hTest using hP
  have hFinite := Set.toFinite (Set.univ : Set I)
  let indices := hFinite.toFinset
  have hIndex (i : I) : i ∈ indices := hFinite.mem_toFinset.mpr (Set.mem_univ i)
  refine ⟨indices.biUnion tests, ?_, ?_⟩
  · intro g hg
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hg
    exact hAnalytic i g hi
  · intro x y hxy
    have hEq : (fun i ↦ P i x) = (fun i ↦ P i y) := funext fun i ↦
      propext (hTest i fun g hg ↦ hxy g (Finset.mem_biUnion.mpr ⟨i, hIndex i, hg⟩))
    exact Iff.of_eq (congrArg Q hEq)

/-- The conjunction of two predicates with analytic sign
presentations has an analytic sign presentation. -/
lemma HasAnalyticSignPresentationAt.and {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {center : E} {P Q : E → Prop}
    (hP : HasAnalyticSignPresentationAt center P) (hQ : HasAnalyticSignPresentationAt center Q) :
    HasAnalyticSignPresentationAt center (fun x ↦ P x ∧ Q x) := by
  classical
  -- Matching all signs in the union matches each of the two predicates.
  obtain ⟨A, hA, hPA⟩ := hP
  obtain ⟨B, hB, hQB⟩ := hQ
  refine ⟨A ∪ B, ?_, ?_⟩
  · intro g hg
    exact (Finset.mem_union.mp hg).elim (hA g) (hB g)
  · intro x y hxy
    exact (hPA fun g hg ↦ hxy g (Finset.mem_union_left B hg)).and
      (hQB fun g hg ↦ hxy g (Finset.mem_union_right A hg))

/-- Evaluating a polynomial on analytic coordinates is analytic. -/
lemma analyticAtEvalOfAnalytic {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {center : E} {val : I → E → ℝ} (hVal : ∀ i, AnalyticAt ℝ (val i) center)
    (P : MvPolynomial I ℝ) :
    AnalyticAt ℝ (fun x ↦ MvPolynomial.eval (fun i ↦ val i x) P) center := by
  -- Constants, sums, and products with a coordinate suffice for polynomial evaluation.
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (analyticAt_const (v := a))
  | add p q hp hq =>
    exact (hp.add hq).congr (Filter.Eventually.of_forall fun x ↦
      (map_add (MvPolynomial.eval (fun i ↦ val i x)) p q).symm)
  | mul_X p i hp =>
    refine (hp.mul (hVal i)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have hEval := map_mul (MvPolynomial.eval (fun j ↦ val j x)) p (MvPolynomial.X i)
    rw [MvPolynomial.eval_X] at hEval
    exact hEval.symm
