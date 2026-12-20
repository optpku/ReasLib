/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral.Function.Indicator
public import ReasLib.Analysis.Convex.Polyhedral.Function.Conjugate
public import ReasLib.Analysis.Convex.Conjugate.Indicator
import Mathlib.Tactic

/-!
# Support functions and polars of polyhedra

A closed convex set in a finite real coordinate space is polyhedral exactly
when its extended-real support function is polyhedral. The equivalence uses
Fenchel conjugation between the support function and the set's extended
indicator. In particular, the height-one sublevel set of a polyhedron's
support function is a polyhedron and is its polar.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 19.
-/

public section

open scoped BigOperators

/-- The extended-real support function of a polyhedral set is polyhedral. -/
lemma IsPolyhedralConvexSet.supportFunction
    {n : ℕ} {C : Set (Fin n → ℝ)}
    (hCpoly : IsPolyhedralConvexSet n C) :
    IsPolyhedralConvexFunction n (SupportFunction.coordinate C) := by
  have h :=
    polyhedralConvexFunction_fenchelConjugate n (_root_.extendedIndicator C) hCpoly.extendedIndicator
  rwa [ERealConvex.fenchelConjugate_extendedIndicator_eq_coordinate] at h

/-- A closed convex coordinate set is polyhedral if and only if its extended-real
support function is polyhedral. -/
theorem isPolyhedralConvexSet_iff_supportFunction
    (n : ℕ) (C : Set (Fin n → ℝ)) :
    IsClosed C → Convex ℝ C →
      (IsPolyhedralConvexSet n C ↔
        IsPolyhedralConvexFunction n (SupportFunction.coordinate C)) := by
  intro hClosed hConv
  refine ⟨IsPolyhedralConvexSet.supportFunction, ?_⟩
  intro hSupport
  have h := polyhedralConvexFunction_fenchelConjugate n (SupportFunction.coordinate C) hSupport
  rw [ERealConvex.conjugate_support_eq_extendedIndicator_closure C hConv, hClosed.closure_eq] at h
  exact h.of_extendedIndicator

/-- The level-one support sublevel set of the empty set is all of coordinate space,
which has a presentation with zero halfspaces. -/
private lemma IsPolyhedralConvexSet.empty_polar_sublevel
    (n : ℕ) :
    IsPolyhedralConvexSet n
      {xStar : Fin n → ℝ | SupportFunction.coordinate (∅ : Set (Fin n → ℝ)) xStar ≤ (1 : EReal)} := by
  refine (isPolyhedralConvexSet_iff_exists_finite_halfspaces n _).2
    ⟨0, Fin.elim0, Fin.elim0, ?_⟩
  ext x
  simp [SupportFunction.coordinate_apply]

/-- A finite family of affine upper bounds with the first thresholds increased
by one defines a polyhedral set. -/
private lemma IsPolyhedralConvexSet.piecewise_bounds
    {n k m : ℕ} {b : Fin m → Fin n → ℝ} {β : Fin m → ℝ} :
    IsPolyhedralConvexSet n
      {x : Fin n → ℝ |
        ∀ i : Fin m, (∑ j, x j * b i j) ≤ (if (i : ℕ) < k then β i + 1 else β i)} := by
  refine (isPolyhedralConvexSet_iff_exists_finite_halfspaces n _).2
    ⟨m, b, (fun i => if (i : ℕ) < k then β i + 1 else β i), ?_⟩
  ext x
  simp [dotProduct]

/-- The polar of a polyhedral convex set, given by the level-one support sublevel
set, is polyhedral. -/
theorem IsPolyhedralConvexSet.polar
    (n : ℕ) (C : Set (Fin n → ℝ)) :
    IsPolyhedralConvexSet n C →
      IsPolyhedralConvexSet n
        {xStar | SupportFunction.coordinate C xStar ≤ (1 : EReal)} := by
  intro hCpoly
  by_cases hCempty : C = ∅
  · subst hCempty
    simpa using IsPolyhedralConvexSet.empty_polar_sublevel (n := n)
  have hCne : C.Nonempty := Set.nonempty_iff_ne_empty.mpr hCempty
  have hSupportPoly := hCpoly.supportFunction
  have hSupportNonbot := SupportFunction.coordinate_ne_bot_of_nonempty hCne
  rcases
    (PolyhedralConvexFunction.iff_maxAffine_add_extendedIndicator
      n (SupportFunction.coordinate C)).1 ⟨hSupportPoly, hSupportNonbot⟩ with
    ⟨k, m, b, β, _, hrepr⟩
  let D : Set (Fin n → ℝ) :=
    {y | ∀ i : Fin m, k ≤ (i : ℕ) → (∑ j, y j * b i j) ≤ β i}
  have hreprD :
      SupportFunction.coordinate C =
        fun x =>
          ((sSup {r : ℝ |
              ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
            _root_.extendedIndicator (C := D) x := by
    simpa [D] using hrepr
  let P : Set (Fin n → ℝ) :=
    {x | ∀ i : Fin m, (∑ j, x j * b i j) ≤ (if (i : ℕ) < k then β i + 1 else β i)}
  have hSetEq :
      {xStar | SupportFunction.coordinate C xStar ≤ (1 : EReal)} = P := by
    ext x
    constructor
    · intro hx
      have hreprx := congrArg (fun g : (Fin n → ℝ) → EReal => g x) hreprD
      have hx_main :
          ((sSup {r : ℝ |
              ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
              _root_.extendedIndicator (C := D) x ≤ (1 : EReal) := by
        simpa [hreprx] using hx
      have hxD : x ∈ D := by
        by_contra hxD
        have htop_le_one : (⊤ : EReal) ≤ (1 : EReal) := by
          simpa [hxD] using hx_main
        have hone_top : (1 : EReal) = ⊤ := top_le_iff.mp htop_le_one
        exact EReal.coe_ne_top (1 : ℝ) (by simpa using hone_top)
      intro i
      by_cases hki : (i : ℕ) < k
      · have hsup_le_one :
          ((sSup {r : ℝ |
              ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) ≤
            (1 : EReal) := by
          simpa [hxD] using hx_main
        have hsup_real_le_one :
            sSup {r : ℝ |
              ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} ≤ 1 := by
          exact_mod_cast hsup_le_one
        let S : Set ℝ :=
          {r : ℝ | ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i}
        have hSfinite : S.Finite := by
          refine (Set.finite_range (fun i : Fin m => (∑ j, x j * b i j) - β i)).subset ?_
          intro r hr
          rcases hr with ⟨i, hki', rfl⟩
          exact ⟨i, rfl⟩
        have hSbdd : BddAbove S := hSfinite.bddAbove
        have hbound_all : ∀ r : ℝ, r ∈ S → r ≤ 1 := by
          intro r hr
          exact le_trans (le_csSup hSbdd hr) hsup_real_le_one
        have hbound_i : (∑ j, x j * b i j) - β i ≤ 1 := by
          exact hbound_all _ ⟨i, hki, rfl⟩
        have hbound_i' : (∑ j, x j * b i j) ≤ β i + 1 := by
          linarith
        simpa [hki] using hbound_i'
      · have hki_ge : k ≤ (i : ℕ) := Nat.le_of_not_lt hki
        have hbound_i : (∑ j, x j * b i j) ≤ β i := hxD i hki_ge
        simpa [hki] using hbound_i
    · intro hxP
      have hreprx := congrArg (fun g : (Fin n → ℝ) → EReal => g x) hreprD
      have hxD : x ∈ D := by
        intro i hki_ge
        have hxi : (∑ j, x j * b i j) ≤ (if (i : ℕ) < k then β i + 1 else β i) := hxP i
        have hki_not : ¬ (i : ℕ) < k := Nat.not_lt.mpr hki_ge
        simpa [hki_not] using hxi
      have hsup_real_le_one :
          sSup {r : ℝ |
            ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} ≤ 1 := by
        let S : Set ℝ :=
          {r : ℝ | ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i}
        have hs : ∀ r : ℝ, r ∈ S → r ≤ 1 := by
          intro r hr
          rcases hr with ⟨i, hki, rfl⟩
          have hxi : (∑ j, x j * b i j) ≤ (if (i : ℕ) < k then β i + 1 else β i) := hxP i
          have hxi' : (∑ j, x j * b i j) ≤ β i + 1 := by
            simpa [hki] using hxi
          linarith
        by_cases hS : S.Nonempty
        · exact csSup_le hS hs
        · have hS_empty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
          simp [S, hS_empty]
      have hsup_le_one :
          ((sSup {r : ℝ |
              ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) ≤
            (1 : EReal) := by
        exact_mod_cast hsup_real_le_one
      calc
        SupportFunction.coordinate C x =
            ((sSup {r : ℝ |
                ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
              _root_.extendedIndicator (C := D) x := hreprx
        _ =
            ((sSup {r : ℝ |
                ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) := by
              simp [hxD]
        _ ≤ (1 : EReal) := hsup_le_one
  have hPpoly : IsPolyhedralConvexSet n P := by
    simpa [P] using
      (IsPolyhedralConvexSet.piecewise_bounds
        (n := n) (k := k) (m := m) (b := b) (β := β))
  simpa [hSetEq, P] using hPpoly
