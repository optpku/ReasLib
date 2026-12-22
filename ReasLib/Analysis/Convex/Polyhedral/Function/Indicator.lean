/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral.Function.MaxAffine
public import ReasLib.Analysis.Convex.Polyhedral.CoordinateHalfspaces

/-!
# Polyhedral sets and their indicator functions

A set in real coordinate space is polyhedral exactly when its extended-real
indicator function is polyhedral convex. The indicator is zero on the set
and plus infinity outside it. In a representation of the function as a
finite maximum of affine functions plus an indicator, the finite-valued
domain recovers the original set.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 19.
-/

public section

open scoped BigOperators

/-- The extended indicator of a polyhedral set is polyhedral, using the max-affine
representation with no affine terms. -/
lemma IsPolyhedralConvexSet.extendedIndicator
    {n : ℕ} {C : Set (Fin n → ℝ)}
    (hCpoly : IsPolyhedralConvexSet n C) :
    IsPolyhedralConvexFunction n (_root_.extendedIndicator C) := by
  rcases (isPolyhedralConvexSet_iff_exists_finite_halfspaces n C).1 hCpoly with
    ⟨m, b, β, hCeq⟩
  have hrepr :
      ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
        k ≤ m ∧
          _root_.extendedIndicator C =
            (fun x =>
              ((sSup {r : ℝ |
                  ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
                _root_.extendedIndicator
                  (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                    (∑ j, y j * b i j) ≤ β i})
                  x) := by
    refine ⟨0, m, b, β, Nat.zero_le m, ?_⟩
    funext x
    let D : Set (Fin n → ℝ) :=
      {y | ∀ i : Fin m, (0 : ℕ) ≤ (i : ℕ) → (∑ j, y j * b i j) ≤ β i}
    have hD : D = C := by
      calc
        D = {y : Fin n → ℝ | ∀ i : Fin m, (∑ j, y j * b i j) ≤ β i} := by
              ext y
              simp [D]
        _ = ⋂ i, {y : Fin n → ℝ | y ⬝ᵥ b i ≤ β i} := by
              ext y
              simp [dotProduct]
        _ = C := by
              exact hCeq.symm
    calc
      _root_.extendedIndicator C x = _root_.extendedIndicator (C := D) x := by
        simp [hD]
      _ = (0 : EReal) + _root_.extendedIndicator (C := D) x := by
        simp
      _ =
          ((sSup {r : ℝ |
            ∃ i : Fin m, (i : ℕ) < 0 ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
            _root_.extendedIndicator (C := D) x := by
        simp
  exact
    ((PolyhedralConvexFunction.iff_maxAffine_add_extendedIndicator
      n (_root_.extendedIndicator C)).2 hrepr).1

/-- If one extended indicator equals a max-affine function plus another extended
indicator, their underlying sets agree. -/
private lemma PolyhedralConvexFunction.indicator_set_eq_of_representation
    {n k m : ℕ} {C D : Set (Fin n → ℝ)}
    {b : Fin m → Fin n → ℝ} {β : Fin m → ℝ}
    (hrepr :
      _root_.extendedIndicator C =
        fun x =>
          ((sSup {r : ℝ |
              ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
            _root_.extendedIndicator (C := D) x) :
    C = D := by
  ext x
  constructor
  · intro hxC
    by_contra hxD
    have hreprx := congrArg (fun g : (Fin n → ℝ) → EReal => g x) hrepr
    have hzero_top : (0 : EReal) = (⊤ : EReal) := by
      calc
        (0 : EReal) = _root_.extendedIndicator C x := by
          simp [hxC]
        _ =
            ((sSup {r : ℝ |
                ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
              _root_.extendedIndicator (C := D) x := hreprx
        _ = (⊤ : EReal) := by
          simp [hxD]
    have hzero_ne_top : (0 : EReal) ≠ (⊤ : EReal) := by
      simp
    exact hzero_ne_top hzero_top
  · intro hxD
    by_contra hxC
    have hreprx := congrArg (fun g : (Fin n → ℝ) → EReal => g x) hrepr
    have htop_coe :
        (⊤ : EReal) =
          ((sSup {r : ℝ |
              ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) := by
      calc
        (⊤ : EReal) = _root_.extendedIndicator C x := by
          simp [hxC]
        _ =
            ((sSup {r : ℝ |
                ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
              _root_.extendedIndicator (C := D) x := hreprx
        _ =
            ((sSup {r : ℝ |
                ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) := by
              simp [hxD]
    exact (EReal.coe_ne_top _) htop_coe.symm

/-- A set is polyhedral if its extended indicator is polyhedral. -/
lemma IsPolyhedralConvexFunction.of_extendedIndicator
    {n : ℕ} {C : Set (Fin n → ℝ)}
    (hIndicatorPoly : IsPolyhedralConvexFunction n (_root_.extendedIndicator C)) :
    IsPolyhedralConvexSet n C := by
  have hIndicatorNonbot :
      ∀ x : Fin n → ℝ, _root_.extendedIndicator C x ≠ (⊥ : EReal) := by
    intro x
    by_cases hx : x ∈ C <;> simp [hx]
  rcases
    (PolyhedralConvexFunction.iff_maxAffine_add_extendedIndicator
      n (_root_.extendedIndicator C)).1 ⟨hIndicatorPoly, hIndicatorNonbot⟩ with
    ⟨k, m, b, β, _, hrepr⟩
  let D : Set (Fin n → ℝ) :=
    {y | ∀ i : Fin m, k ≤ (i : ℕ) → (∑ j, y j * b i j) ≤ β i}
  have hreprD :
      _root_.extendedIndicator C =
        fun x =>
          ((sSup {r : ℝ |
              ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
            _root_.extendedIndicator (C := D) x := by
    simpa [D] using hrepr
  have hCD : C = D :=
    PolyhedralConvexFunction.indicator_set_eq_of_representation
      (C := C) (D := D) (b := b) (β := β) hreprD
  have hDpoly : IsPolyhedralConvexSet n D := by
    refine (isPolyhedralConvexSet_iff_exists_finite_halfspaces n D).2 ?_
    let b' : Fin m → Fin n → ℝ := fun i => if k ≤ (i : ℕ) then b i else 0
    let β' : Fin m → ℝ := fun i => if k ≤ (i : ℕ) then β i else 0
    refine ⟨m, b', β', ?_⟩
    ext y
    constructor
    · intro hy
      refine Set.mem_iInter.mpr ?_
      intro i
      by_cases hki : k ≤ (i : ℕ)
      · have hyi : (∑ j, y j * b i j) ≤ β i := hy i hki
        change y ⬝ᵥ b' i ≤ β' i
        simpa only [b', β', ite_eq_left hki, dotProduct] using hyi
      · simp [b', β', hki]
    · intro hy i hki
      have hmem : y ∈ {y : Fin n → ℝ | y ⬝ᵥ b' i ≤ β' i} :=
        Set.mem_iInter.mp hy i
      change y ⬝ᵥ b' i ≤ β' i at hmem
      simpa only [b', β', ite_eq_left hki, dotProduct] using hmem
  simpa [hCD] using hDpoly
