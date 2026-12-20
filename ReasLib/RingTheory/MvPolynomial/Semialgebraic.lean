/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.Set.Prod
public import Mathlib.Basic.Sign.Defs
import Mathlib.Basic.Sign.Basic
public import Mathlib.Logic.Equiv.Prod

/-!
# Semialgebraic sets

A set of real tuples with a finite coordinate type is semialgebraic if it is a finite
union of sets given by simultaneous polynomial equations and strict inequalities.
Equivalently, membership is determined by the signs of finitely many polynomials.

Semialgebraic sets are closed under finite unions, finite intersections,
complements, and products. Pullback along a map of coordinate types corresponds
to renaming variables in the defining polynomials.
-/

public section

universe u v w

namespace Set

/-- A semialgebraic set is a finite union of intersections given by polynomial equalities
and strict polynomial inequalities. -/
@[expose] def isSemialgebraic {ι : Type u} [Finite ι] (S : Set (ι → ℝ)) : Prop :=
  ∃ pieces tests : ℕ, ∃ eqPoly ltPoly : Fin pieces → Fin tests → MvPolynomial ι ℝ,
    ∀ point, point ∈ S ↔ ∃ piece, ∀ test,
      MvPolynomial.eval point (eqPoly piece test) = 0 ∧
        MvPolynomial.eval point (ltPoly piece test) < 0

/-- Semialgebraicity is equivalent to the existence of a finite polynomial presentation. -/
theorem isSemialgebraic_iff {ι : Type u} [Finite ι] {S : Set (ι → ℝ)} :
    S.isSemialgebraic ↔
      ∃ pieces tests : ℕ, ∃ eqPoly ltPoly : Fin pieces → Fin tests → MvPolynomial ι ℝ,
        ∀ point, point ∈ S ↔ ∃ piece, ∀ test,
          MvPolynomial.eval point (eqPoly piece test) = 0 ∧
            MvPolynomial.eval point (ltPoly piece test) < 0 := by
  -- The definition already gives the required polynomial presentation.
  rfl

/-- Pulling back by a coordinate map preserves semialgebraicity. A finite polynomial
presentation of the preimage is obtained by renaming the variables in each polynomial. -/
lemma isSemialgebraic_preimage {ι : Type u} {κ : Type v} [Finite ι] [Finite κ]
    (relabel : ι → κ) {S : Set (ι → ℝ)} (hS : S.isSemialgebraic) :
    ((fun point : κ → ℝ ↦ point ∘ relabel) ⁻¹' S).isSemialgebraic := by
  obtain ⟨pieces, tests, eqPoly, ltPoly, hPresentation⟩ := isSemialgebraic_iff.mp hS
  -- Keep the same pieces and tests, renaming both polynomial families.
  refine isSemialgebraic_iff.mpr ⟨pieces, tests,
    fun piece test ↦ MvPolynomial.rename relabel (eqPoly piece test),
    fun piece test ↦ MvPolynomial.rename relabel (ltPoly piece test), ?_⟩
  intro point
  -- Evaluating the renamed polynomials pulls back the valuation by the same map.
  simpa only [mem_preimage, MvPolynomial.eval_rename] using hPresentation (point ∘ relabel)

/-- Semialgebraicity is invariant under relabeling the coordinate indices. -/
theorem isSemialgebraic_preimage_iff {ι : Type u} {κ : Type v} [Finite ι] [Finite κ]
    (relabel : ι ≃ κ) (S : Set (ι → ℝ)) :
    ((fun point : κ → ℝ ↦ point ∘ relabel) ⁻¹' S).isSemialgebraic ↔ S.isSemialgebraic := by
  refine ⟨?_, isSemialgebraic_preimage relabel⟩
  intro hS
  -- Pull back a second time along the inverse to recover the original set.
  have hRoundTrip : (fun point : ι → ℝ ↦ point ∘ relabel.symm) ⁻¹'
      ((fun point : κ → ℝ ↦ point ∘ relabel) ⁻¹' S) = S := by
    ext point
    have hPoint : (point ∘ relabel.symm) ∘ relabel = point := by
      funext index
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    simp only [mem_preimage, hPoint]
  rw [← hRoundTrip]
  exact isSemialgebraic_preimage relabel.symm hS

end Set

/-- Finite types of pieces and tests give a semialgebraic
presentation without a prescribed enumeration of either type. -/
theorem Set.isSemialgebraic_of_finitePresentation {coord Piece Test : Type*}
    [Finite coord] [Finite Piece] [Finite Test] {region : Set (coord → ℝ)}
    (eqPoly ltPoly : Piece → Test → MvPolynomial coord ℝ)
    (hPresentation : ∀ point, point ∈ region ↔ ∃ piece, ∀ test,
      MvPolynomial.eval point (eqPoly piece test) = 0 ∧
        MvPolynomial.eval point (ltPoly piece test) < 0) : region.isSemialgebraic := by
  obtain ⟨pieces, ⟨pieceIndex⟩⟩ := Finite.exists_equiv_fin Piece
  obtain ⟨tests, ⟨testIndex⟩⟩ := Finite.exists_equiv_fin Test
  -- Reindex both polynomial families by the inverses of the enumerations.
  refine isSemialgebraic_iff.mpr ⟨pieces, tests,
    fun piece test ↦ eqPoly (pieceIndex.symm piece) (testIndex.symm test),
    fun piece test ↦ ltPoly (pieceIndex.symm piece) (testIndex.symm test), ?_⟩
  intro point
  rw [hPresentation point]
  constructor
  · rintro ⟨piece, hPiece⟩
    refine ⟨pieceIndex piece, fun test ↦ ?_⟩
    simpa only [Equiv.symm_apply_apply] using hPiece (testIndex.symm test)
  · rintro ⟨piece, hPiece⟩
    refine ⟨pieceIndex.symm piece, fun test ↦ ?_⟩
    simpa only [Equiv.symm_apply_apply] using hPiece (testIndex test)

/-- A specified polynomial sign is expressed by
one polynomial equality and one strict polynomial inequality. -/
private lemma MvPolynomial.existsSignTest {coord : Type*} (poly : MvPolynomial coord ℝ)
    (signValue : SignType) : ∃ eqPoly ltPoly : MvPolynomial coord ℝ, ∀ point,
    SignType.sign (eval point poly) = signValue ↔
      eval point eqPoly = 0 ∧ eval point ltPoly < 0 := by
  -- Use an identically true test in the unused slot of each pair.
  cases signValue with
  | zero =>
    refine ⟨poly, -1, fun point ↦ ?_⟩
    simp only [SignType.zero_eq_zero, sign_eq_zero_iff, map_neg, map_one, neg_lt_zero,
      zero_lt_one, and_true]
  | neg =>
    refine ⟨0, poly, fun point ↦ ?_⟩
    simp only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff, map_zero, true_and]
  | pos =>
    refine ⟨0, -poly, fun point ↦ ?_⟩
    simp only [SignType.pos_eq_one, sign_eq_one_iff, map_zero, map_neg, neg_lt_zero, true_and]

/-- A set is semialgebraic exactly when membership
is determined by the evaluation signs of finitely many polynomials. -/
theorem Set.isSemialgebraic_iff_finite_sign_support {coord : Type*} [Finite coord]
    {region : Set (coord → ℝ)} : region.isSemialgebraic ↔
    ∃ polys : Set (MvPolynomial coord ℝ), polys.Finite ∧
      ∀ point other : coord → ℝ, (∀ poly ∈ polys,
        SignType.sign (MvPolynomial.eval point poly) =
          SignType.sign (MvPolynomial.eval other poly)) → (point ∈ region ↔ other ∈ region) := by
  classical
  constructor
  · intro hRegion
    obtain ⟨pieces, tests, eqPoly, ltPoly, hPresentation⟩ := isSemialgebraic_iff.mp hRegion
    let equalities := range fun pair : Fin pieces × Fin tests ↦ eqPoly pair.1 pair.2
    let inequalities := range fun pair : Fin pieces × Fin tests ↦ ltPoly pair.1 pair.2
    refine ⟨equalities ∪ inequalities, (finite_range _).union (finite_range _), ?_⟩
    intro point other hSigns
    -- All tests in every piece are unchanged when the support signs agree.
    rw [hPresentation point, hPresentation other]
    refine exists_congr fun piece ↦ forall_congr' fun test ↦ ?_
    have hEq := hSigns (eqPoly piece test) (Or.inl (mem_range_self (piece, test)))
    have hLt := hSigns (ltPoly piece test) (Or.inr (mem_range_self (piece, test)))
    simpa only [sign_eq_zero_iff, sign_eq_neg_one_iff] using
      and_congr (Iff.of_eq (congrArg (· = 0) hEq)) (Iff.of_eq (congrArg (· = -1) hLt))
  · rintro ⟨polys, hPolys, hInvariant⟩
    let tests := hPolys.toFinset
    let profile (point : coord → ℝ) (test : tests) :=
      SignType.sign (MvPolynomial.eval point test.val)
    let profiles := profile '' region
    -- Use precisely the realized sign profiles as the pieces of the presentation.
    choose eqPoly ltPoly hTest using fun (piece : profiles) (test : tests) ↦
      MvPolynomial.existsSignTest test.val (piece.val test)
    refine isSemialgebraic_of_finitePresentation eqPoly ltPoly ?_
    intro point
    constructor
    · intro hPoint
      refine ⟨⟨profile point, mem_image_of_mem profile hPoint⟩, fun test ↦ ?_⟩
      exact (hTest _ test point).mp rfl
    · rintro ⟨piece, hPiece⟩
      obtain ⟨representative, hRepresentative, hProfile⟩ := piece.property
      have hAgree : profile point = piece.val :=
        funext fun test ↦ (hTest piece test point).mpr (hPiece test)
      -- Compare with a point of the set having this profile.
      refine (hInvariant representative point ?_).mp hRepresentative
      intro poly hPoly
      let test : tests := ⟨poly, hPolys.mem_toFinset.mpr hPoly⟩
      exact congrFun (hProfile.trans hAgree.symm) test

/-- A finite family of semialgebraic sets has one finite
polynomial sign support that determines membership in every member of the family. -/
private lemma Set.existsCommonFiniteSignSupport {coord index : Type*} [Finite coord] [Finite index]
    {family : index → Set (coord → ℝ)} (hFamily : ∀ idx, (family idx).isSemialgebraic) :
    ∃ polys : Set (MvPolynomial coord ℝ), polys.Finite ∧
      ∀ point other : coord → ℝ, (∀ poly ∈ polys,
        SignType.sign (MvPolynomial.eval point poly) =
          SignType.sign (MvPolynomial.eval other poly)) →
          ∀ idx, point ∈ family idx ↔ other ∈ family idx := by
  classical
  choose supports hFinite hInvariant using
    fun idx ↦ isSemialgebraic_iff_finite_sign_support.mp (hFamily idx)
  -- Agreement on the union implies agreement on each member's support.
  refine ⟨⋃ idx, supports idx, finite_iUnion hFinite, fun point other hSigns idx ↦ ?_⟩
  exact hInvariant idx point other fun poly hPoly ↦ hSigns poly (mem_iUnion_of_mem idx hPoly)

/-- A finite union of semialgebraic sets is semialgebraic. -/
lemma Set.isSemialgebraic_iUnion {coord : Type u} {index : Type w} [Finite coord] [Finite index]
    {family : index → Set (coord → ℝ)} (hFamily : ∀ idx, (family idx).isSemialgebraic) :
    (⋃ idx, family idx).isSemialgebraic := by
  obtain ⟨polys, hFinite, hInvariant⟩ := existsCommonFiniteSignSupport hFamily
  -- The same index witnesses membership in the union at either point.
  refine isSemialgebraic_iff_finite_sign_support.mpr ⟨polys, hFinite, ?_⟩
  intro point other hSigns
  simp only [mem_iUnion]
  exact exists_congr (hInvariant point other hSigns)

/-- A finite intersection of semialgebraic sets is semialgebraic. -/
lemma Set.isSemialgebraic_iInter {coord : Type u} {index : Type w} [Finite coord] [Finite index]
    {family : index → Set (coord → ℝ)} (hFamily : ∀ idx, (family idx).isSemialgebraic) :
    (⋂ idx, family idx).isSemialgebraic := by
  obtain ⟨polys, hFinite, hInvariant⟩ := existsCommonFiniteSignSupport hFamily
  -- On each sign profile, membership in all the sets is constant.
  refine isSemialgebraic_iff_finite_sign_support.mpr ⟨polys, hFinite, ?_⟩
  intro point other hSigns
  simp only [mem_iInter]
  exact forall_congr' (hInvariant point other hSigns)

/-- The complement of a semialgebraic set is semialgebraic. -/
lemma Set.isSemialgebraic_compl {coord : Type u} [Finite coord]
    {region : Set (coord → ℝ)} (hRegion : region.isSemialgebraic) :
    (regionᶜ).isSemialgebraic := by
  obtain ⟨polys, hFinite, hInvariant⟩ := isSemialgebraic_iff_finite_sign_support.mp hRegion
  -- The same support determines nonmembership as well as membership.
  refine isSemialgebraic_iff_finite_sign_support.mpr ⟨polys, hFinite, ?_⟩
  intro point other hSigns
  simpa only [mem_compl_iff] using (hInvariant point other hSigns).not

/-- The Cartesian product of semialgebraic sets is semialgebraic
in the real coordinate space indexed by the sum of the two coordinate types. -/
lemma Set.isSemialgebraic_prod {left : Type u} {right : Type v} [Finite left] [Finite right]
    {leftSet : Set (left → ℝ)} {rightSet : Set (right → ℝ)}
    (hLeft : leftSet.isSemialgebraic) (hRight : rightSet.isSemialgebraic) :
    (Equiv.sumArrowEquivProdArrow left right ℝ ⁻¹' (leftSet ×ˢ rightSet)).isSemialgebraic := by
  -- Intersect the preimages under the two coordinate restrictions.
  change ((fun point : left ⊕ right → ℝ ↦ (point ∘ Sum.inl, point ∘ Sum.inr)) ⁻¹'
    (leftSet ×ˢ rightSet)).isSemialgebraic
  rw [mk_preimage_prod, inter_eq_iInter]
  refine isSemialgebraic_iInter fun side ↦ ?_
  cases side
  · exact isSemialgebraic_preimage Sum.inr hRight
  · exact isSemialgebraic_preimage Sum.inl hLeft

open SignType

/-- A finite indexed disjunction of conjunctions of equations and
strict inequalities is a semialgebraic presentation. -/
private lemma semialgebraicOfClauses {ι α β : Type*} [Finite ι] [Finite α] [Finite β]
    (equations inequalities : α → β → MvPolynomial ι ℝ) :
    Set.isSemialgebraic {x | ∃ a, ∀ b,
      MvPolynomial.eval x (equations a b) = 0 ∧ MvPolynomial.eval x (inequalities a b) < 0} := by
  exact Set.isSemialgebraic_of_finitePresentation equations inequalities (fun _ ↦ Iff.rfl)

/-- Semialgebraic membership is determined by finitely many
polynomial signs. -/
private lemma Set.isSemialgebraic_iff_signInvariant {ι : Type*} [Finite ι]
    {S : Set (ι → ℝ)} : S.isSemialgebraic ↔
      ∃ tests : Finset (MvPolynomial ι ℝ), ∀ x y,
        (∀ p ∈ tests, sign (MvPolynomial.eval x p) = sign (MvPolynomial.eval y p)) →
        (x ∈ S ↔ y ∈ S) := by
  classical
  rw [Set.isSemialgebraic_iff_finite_sign_support]
  constructor
  · rintro ⟨tests, ht, h⟩
    exact ⟨ht.toFinset, fun x y he ↦ h x y (fun p hp ↦ he p (ht.mem_toFinset.mpr hp))⟩
  · rintro ⟨tests, h⟩
    exact ⟨↑tests, tests.finite_toSet, h⟩

/-- A prescribed sign requires one equation or one strict inequality. -/
private lemma polynomialSignClause {ι : Type*} (x : ι → ℝ) (p : MvPolynomial ι ℝ)
    (s : SignType) :
    sign (MvPolynomial.eval x p) = s ↔
      MvPolynomial.eval x (if s = 0 then p else 0) = 0 ∧
      MvPolynomial.eval x (if s = -1 then p else if s = 1 then -p else -1) < 0 := by
  -- The unused equality is `0 = 0`; the unused strict test is `-1 < 0`.
  rcases SignType.trichotomy s with h | h | h
  all_goals subst s
  · simp [sign_eq_neg_one_iff]
  · simp [sign_eq_zero_iff]
  · simp [sign_eq_one_iff]

/-- A predicate on finitely many polynomial signs defines
a semialgebraic set. -/
private lemma semialgebraicOfSigns {ι α : Type*} [Finite ι] [Finite α]
    (p : α → MvPolynomial ι ℝ) (P : (α → SignType) → Prop) :
    Set.isSemialgebraic {x | P (fun a ↦ sign (MvPolynomial.eval x (p a)))} := by
  refine Set.isSemialgebraic_iff_finite_sign_support.mpr
    ⟨Set.range p, Set.finite_range _, fun x y h ↦ ?_⟩
  have e : (fun a ↦ sign (MvPolynomial.eval x (p a))) =
      (fun a ↦ sign (MvPolynomial.eval y (p a))) :=
    funext fun a ↦ h _ (Set.mem_range_self a)
  simp only [Set.mem_ofPred_eq, e]

/-- A finite conjunction of polynomial equations is semialgebraic. -/
lemma Set.isSemialgebraic_of_equations {ι α : Type*} [Finite ι] [Finite α]
    (p : α → MvPolynomial ι ℝ) : Set.isSemialgebraic {x | ∀ a, MvPolynomial.eval x (p a) = 0} := by
  -- Test for the zero sign in each coordinate of the sign vector.
  simpa only [sign_eq_zero_iff] using semialgebraicOfSigns p (fun s ↦ ∀ a, s a = 0)

/-- A strict polynomial inequality defines a semialgebraic set. -/
lemma Set.isSemialgebraic_of_strict_test {ι : Type*} [Finite ι] (p : MvPolynomial ι ℝ) :
    Set.isSemialgebraic {x | MvPolynomial.eval x p < 0} := by
  -- Test for the negative sign of the sole polynomial.
  simpa only [sign_eq_neg_one_iff] using semialgebraicOfSigns (fun _ : Unit ↦ p) (fun s ↦ s () = -1)

/-- Semialgebraic predicates are closed under all finite Boolean
combinations. -/
lemma Set.isSemialgebraic_of_finite_predicates {ι α : Type*} [Finite ι] [Finite α]
    (P : α → (ι → ℝ) → Prop) (hP : ∀ a, Set.isSemialgebraic {x | P a x})
    (Q : (α → Prop) → Prop) : Set.isSemialgebraic {x | Q (fun a ↦ P a x)} := by
  obtain ⟨tests, hFinite, inv⟩ := Set.existsCommonFiniteSignSupport
    (family := fun a ↦ {x | P a x}) hP
  refine Set.isSemialgebraic_iff_finite_sign_support.mpr ⟨tests, hFinite, fun x y h ↦ ?_⟩
  have e : (fun a ↦ P a x) = (fun a ↦ P a y) := funext fun a ↦ propext (inv x y h a)
  simp only [mem_ofPred_eq, e]

/-- Any propositional combination of two semialgebraic predicates is
semialgebraic. -/
lemma Set.isSemialgebraic_binary {ι : Type*} [Finite ι] {P Q : (ι → ℝ) → Prop}
    (hP : Set.isSemialgebraic {x | P x}) (hQ : Set.isSemialgebraic {x | Q x})
    (op : Prop → Prop → Prop) : Set.isSemialgebraic {x | op (P x) (Q x)} := by
  -- Index the two input predicates by `Bool`.
  refine Set.isSemialgebraic_of_finite_predicates (fun b ↦ Bool.rec P Q b) ?_ (fun p ↦ op (p false) (p true))
  intro b
  cases b
  · exact hP
  · exact hQ

/-- Pointwise equivalent predicates have the same semialgebraicity. -/
lemma Set.isSemialgebraic.congr {ι : Type*} [Finite ι] {S T : Set (ι → ℝ)}
    (hS : S.isSemialgebraic) (h : ∀ x, x ∈ S ↔ x ∈ T) : T.isSemialgebraic := by
  -- Transfer the result across extensional equality of the sets.
  rwa [← Set.ext h]
