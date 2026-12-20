/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SliceDerivativeDomain
import Mathlib.Tactic

/-!
# Obstructions to the first-variable directional derivative formula

At a finite base point, the directional derivative in the zero
direction is zero. The infimum of the corresponding pairings with
first-variable supergradients is zero exactly when the supergradient
set is nonempty. An empty set gives a pairing infimum of positive
infinity, so the formula fails in the zero direction.

For concave first-variable slices, emptiness also yields opposite
directions with opposite infinite derivative values. The module
isolates the nonempty unbounded case when the formula is assumed
in every first direction and the supergradient set fails to be
both nonempty and bounded.
-/

@[expose] public noncomputable section

namespace EReal
/-- The infimum of extended-real values of a real-valued function detects an empty index set. -/
theorem sInf_coe_image_eq_top_iff_empty {α : Type*} (f : α → ℝ) (s : Set α) :
    sInf ((fun x ↦ (f x : EReal)) '' s) = ⊤ ↔ s = ∅ := by
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hle := sInf_le (s := (fun x ↦ (f x : EReal)) '' s) (Set.mem_image_of_mem _ hx)
    rw [h] at hle
    exact EReal.coe_ne_top _ (top_le_iff.mp hle)
  · rintro rfl
    simp

end EReal

namespace Bifunction

attribute [local instance] Classical.propDecidable
open scoped Pointwise

/-- at a finite base point, the zero-direction saddle difference
quotient is constantly `0`, so the corresponding first-variable directional derivative value is
`0`. -/
lemma directionalLimitInf_zero
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal)) :
    sInf {L : EReal | HasDirectionalLimit K u v 0 0 L} = 0 := by
  let S : Set EReal := {L : EReal | HasDirectionalLimit K u v 0 0 L}
  have hQuotEq :
      directionalDifferenceQuotient K u v 0 0 = fun _ : ℝ => (0 : EReal) := by
    funext t
    simp [directionalDifferenceQuotient, EReal.sub_self hFinite.1 hFinite.2]
  have hZeroTendsto :
      Filter.Tendsto
        (directionalDifferenceQuotient K u v 0 0)
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
        (nhds (0 : EReal)) := by
    rw [hQuotEq]
    simp
  have hZeroMem : (0 : EReal) ∈ S := by
    exact ⟨hFinite.1, hFinite.2, hZeroTendsto⟩
  have hUnique : ∀ L ∈ S, L = 0 := by
    intro L hL
    rcases hL with ⟨_, _, hLlim⟩
    exact tendsto_nhds_unique hLlim hZeroTendsto
  have hS_nonempty : S.Nonempty := ⟨0, hZeroMem⟩
  refine le_antisymm ?_ ?_
  · exact sInf_le hZeroMem
  · exact le_csInf hS_nonempty (by intro L hL; rw [hUnique L hL])

/-- if the first partial subdifferential is empty, then the infimum of
its first-variable pairing image is `⊤` because the image set itself is empty. -/
lemma pairingInf_eq_top_of_empty
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (u' : Fin m → ℝ)
    (hpartialEmpty : firstSupergradients K u v = ∅) :
    sInf
        ((fun uStar : Fin m → ℝ =>
            (((∑ i : Fin m, uStar i * u' i) : ℝ) : EReal)) ''
          firstSupergradients K u v) = ⊤ := by
  simp [hpartialEmpty]

/-- if the first partial subdifferential is nonempty, then the
pairing-infimum cannot be `⊤` because the image set contains a genuine real value. -/
lemma pairingInf_ne_top_of_nonempty
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (u' : Fin m → ℝ)
    (hpartial : Set.Nonempty (firstSupergradients K u v)) :
    sInf
        ((fun uStar : Fin m → ℝ =>
            (((∑ i : Fin m, uStar i * u' i) : ℝ) : EReal)) ''
          firstSupergradients K u v) ≠ (⊤ : EReal) := by
  exact fun h => hpartial.ne_empty ((EReal.sInf_coe_image_eq_top_iff_empty _ _).1 h)

/-- the pairing-infimum equals `⊤` if and only if the first partial
subdifferential is empty, matching the textbook convention `inf ∅ = +∞`. -/
lemma pairingInf_eq_top_iff
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (u' : Fin m → ℝ) :
    (sInf
        ((fun uStar : Fin m → ℝ =>
            (((∑ i : Fin m, uStar i * u' i) : ℝ) : EReal)) ''
          firstSupergradients K u v) = (⊤ : EReal)) ↔
      firstSupergradients K u v = ∅ := by
  exact EReal.sInf_coe_image_eq_top_iff_empty _ _

/-- on the empty-first-partial branch, the zero-direction derivative
infimum is `0` while the corresponding pairing infimum is `⊤`. -/
lemma zeroDirectionValues_of_empty
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hpartialEmpty : firstSupergradients K u v = ∅) :
    sInf {L : EReal | HasDirectionalLimit K u v 0 0 L} = 0 ∧
      sInf
        ((fun uStar : Fin m → ℝ =>
            (((∑ i : Fin m, uStar i * (0 : Fin m → ℝ) i) : ℝ) : EReal)) ''
          firstSupergradients K u v) = ⊤ := by
  constructor
  · -- The zero-direction quotient is constant, so its derivative infimum is exactly `0`.
    exact
      directionalLimitInf_zero
        (K := K) (u := u) (v := v) hFinite
  · -- Emptiness of `∂₁ K(u, v)` forces the zero-direction pairing image to be empty as well.
    exact
      pairingInf_eq_top_of_empty
        (K := K) (u := u) (v := v) (u' := 0) hpartialEmpty

/-- the claimed infimum formula already fails in the zero direction on
the branch where the first partial subdifferential is empty. -/
lemma zeroDirectionFormula_fails_of_empty
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hpartialEmpty : firstSupergradients K u v = ∅) :
    sInf {L : EReal | HasDirectionalLimit K u v 0 0 L} ≠
      sInf
        ((fun uStar : Fin m → ℝ =>
            (((∑ i : Fin m, uStar i * (0 : Fin m → ℝ) i) : ℝ) : EReal)) ''
          firstSupergradients K u v) := by
  rcases
      zeroDirectionValues_of_empty
        (K := K) (u := u) (v := v) hFinite hpartialEmpty with
    ⟨hLeft, hRight⟩
  rw [hLeft, hRight]
  simp

/-- if the zero-direction infimum identity held at a finite base point,
then the first partial subdifferential could not be empty. -/
lemma firstSupergradients_nonempty_of_formula_zero
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hFormula :
      sInf {L : EReal | HasDirectionalLimit K u v 0 0 L} =
        sInf
          ((fun uStar : Fin m → ℝ =>
              (((∑ i : Fin m, uStar i * (0 : Fin m → ℝ) i) : ℝ) : EReal)) ''
            firstSupergradients K u v)) :
    Set.Nonempty (firstSupergradients K u v) := by
  by_contra hPartialNonempty
  rw [Set.not_nonempty_iff_eq_empty] at hPartialNonempty
  exact
    (zeroDirectionFormula_fails_of_empty
      (K := K) (u := u) (v := v) hFinite hPartialNonempty) hFormula

/-- at a finite base point, the zero-direction infimum formula holds
exactly when the first partial subdifferential is nonempty. -/
lemma zeroDirectionFormula_iff_nonempty
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal)) :
    (sInf {L : EReal | HasDirectionalLimit K u v 0 0 L} =
      sInf
        ((fun uStar : Fin m → ℝ =>
            (((∑ i : Fin m, uStar i * (0 : Fin m → ℝ) i) : ℝ) : EReal)) ''
          firstSupergradients K u v)) ↔
      Set.Nonempty (firstSupergradients K u v) := by
  constructor
  · intro hFormula
    exact
      firstSupergradients_nonempty_of_formula_zero
        (K := K) (u := u) (v := v) hFinite hFormula
  · rintro ⟨uStar0, huStar0⟩
    rw [directionalLimitInf_zero
      (K := K) (u := u) (v := v) hFinite]
    have hPairingImage :
        ((fun uStar : Fin m → ℝ =>
            (((∑ i : Fin m, uStar i * (0 : Fin m → ℝ) i) : ℝ) : EReal)) ''
          firstSupergradients K u v) = ({0} : Set EReal) := by
      ext z
      constructor
      · intro hz
        rcases hz with ⟨uStar, huStar, rfl⟩
        simp
      · intro hz
        have hz0 : z = 0 := by
          simpa using hz
        refine ⟨uStar0, huStar0, ?_⟩
        rw [hz0]
        simp
    rw [hPairingImage]
    simp

/-- on the branch where `∂₁ K(u, v)` is not simultaneously nonempty and
bounded, the zero-direction identity survives exactly in the nonempty-unbounded case. -/
lemma zeroDirectionFormula_iff_nonempty_unbounded_of_bad
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hBad :
      ¬ (Set.Nonempty (firstSupergradients K u v) ∧
          Bornology.IsBounded (firstSupergradients K u v))) :
    (sInf {L : EReal | HasDirectionalLimit K u v 0 0 L} =
      sInf
        ((fun uStar : Fin m → ℝ =>
            (((∑ i : Fin m, uStar i * (0 : Fin m → ℝ) i) : ℝ) : EReal)) ''
          firstSupergradients K u v)) ↔
      Set.Nonempty (firstSupergradients K u v) ∧
        ¬ Bornology.IsBounded (firstSupergradients K u v) := by
  constructor
  · intro hFormula
    have hNonempty :
        Set.Nonempty (firstSupergradients K u v) :=
      firstSupergradients_nonempty_of_formula_zero
        (K := K) (u := u) (v := v) hFinite hFormula
    refine ⟨hNonempty, ?_⟩
    intro hBounded
    exact hBad ⟨hNonempty, hBounded⟩
  · rintro ⟨hNonempty, _⟩
    exact
      (zeroDirectionFormula_iff_nonempty
        (K := K) (u := u) (v := v) hFinite).2 hNonempty

/-- if the good nonempty-bounded branch fails, then the only remaining
possibilities are the empty branch and the nonempty-unbounded branch. -/
lemma empty_or_nonempty_unbounded
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hBad :
      ¬ (Set.Nonempty (firstSupergradients K u v) ∧
          Bornology.IsBounded (firstSupergradients K u v))) :
    firstSupergradients K u v = ∅ ∨
      (Set.Nonempty (firstSupergradients K u v) ∧
        ¬ Bornology.IsBounded (firstSupergradients K u v)) := by
  by_cases hNonempty : Set.Nonempty (firstSupergradients K u v)
  · right
    refine ⟨hNonempty, ?_⟩
    intro hBounded
    exact hBad ⟨hNonempty, hBounded⟩
  · left
    exact Set.not_nonempty_iff_eq_empty.mp hNonempty

/-- on the bad branch, either the zero direction already contradicts the
textbook formula or one is forced into the remaining nonempty-unbounded case. -/
lemma zeroFormula_fails_or_nonempty_unbounded
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hBad :
      ¬ (Set.Nonempty (firstSupergradients K u v) ∧
          Bornology.IsBounded (firstSupergradients K u v))) :
    (sInf {L : EReal | HasDirectionalLimit K u v 0 0 L} ≠
      sInf
        ((fun uStar : Fin m → ℝ =>
            (((∑ i : Fin m, uStar i * (0 : Fin m → ℝ) i) : ℝ) : EReal)) ''
          firstSupergradients K u v)) ∨
      (Set.Nonempty (firstSupergradients K u v) ∧
        ¬ Bornology.IsBounded (firstSupergradients K u v)) := by
  rcases empty_or_nonempty_unbounded (K := K) (u := u) (v := v) hBad with
    hEmpty | hRemaining
  · left
    exact
      zeroDirectionFormula_fails_of_empty
        (K := K) (u := u) (v := v) hFinite hEmpty
  · right
    exact hRemaining

/-- if `∂₁ K(u, v)` is empty, then the failure of the textbook formula
is witnessed by the concrete first direction `u' = 0`. -/
lemma exists_failure_of_empty
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hpartialEmpty : firstSupergradients K u v = ∅) :
    ∃ u' : Fin m → ℝ,
      sInf {L : EReal | HasDirectionalLimit K u v u' 0 L} ≠
        sInf
          ((fun uStar : Fin m → ℝ =>
              (((∑ i : Fin m, uStar i * u' i) : ℝ) : EReal)) ''
            firstSupergradients K u v) := by
  refine ⟨0, ?_⟩
  simpa using
    zeroDirectionFormula_fails_of_empty
      (K := K) (u := u) (v := v) hFinite hpartialEmpty

/-- if `∂₁ K(u, v)` is empty, then the full textbook formula cannot hold
for every first direction, because the zero direction already contradicts it. -/
lemma not_forall_formula_of_empty
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hpartialEmpty : firstSupergradients K u v = ∅) :
    ¬ ∀ u' : Fin m → ℝ,
      sInf {L : EReal | HasDirectionalLimit K u v u' 0 L} =
        sInf
          ((fun uStar : Fin m → ℝ =>
              (((∑ i : Fin m, uStar i * u' i) : ℝ) : EReal)) ''
            firstSupergradients K u v) := by
  rcases
      exists_failure_of_empty
        (K := K) (u := u) (v := v) hFinite hpartialEmpty with
    ⟨u', hu'⟩
  intro hFormula
  exact hu' (hFormula u')

/-- if `∂₁ K(u, v)` is empty, then the reflected convex slice has a pair
of opposite first directions whose directional-derivative infima are `⊥` and `⊤`. -/
lemma exists_opposite_infinite_limits_of_empty
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hSaddle : ∀ b, ConvexFunction (fun a => -K a b))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hpartialEmpty : firstSupergradients K u v = ∅) :
    ∃ w : Fin m → ℝ,
      sInf {L : EReal | HasDirectionalLimit K u v w 0 L} = (⊥ : EReal) ∧
        sInf {L : EReal | HasDirectionalLimit K u v (-w) 0 L} = (⊤ : EReal) := by
  let g : (Fin m → ℝ) → EReal := fun x => -K (-x) v
  have hg : ConvexFunction g := by
    simpa [g] using Bifunction.convex_reflectedFirstSlice (K := K) hSaddle v
  have hgu : g (-u) ≠ (⊤ : EReal) ∧ g (-u) ≠ (⊥ : EReal) := by
    simpa [g] using
      Bifunction.finite_reflectedFirstSlice
        (K := K) (u := u) (v := v) hFinite
  have hsliceNotNonempty : ¬ Set.Nonempty (subgradientInequalitySet g (-u)) := by
    intro hsliceNonempty
    have hpartialNonempty :
        Set.Nonempty (firstSupergradients K u v) :=
      (Bifunction.firstSupergradients_nonempty_iff
        (K := K) (u := u) (v := v)).2 hsliceNonempty
    rw [hpartialEmpty] at hpartialNonempty
    simp at hpartialNonempty
  rcases
      (ERealConvex.subdiff_or_directional_infinite
        g hg (-u) hgu).2 hsliceNotNonempty with
    ⟨⟨w, hwBot, hwTop⟩, _⟩
  have hphiEq :
      Bifunction.reflectedDirectionalDerivative K u v =
        upperDirectionalDerivativeAt g (-u) := by
    simpa [g] using
      Bifunction.reflectedDerivative_eq_sliceDerivative
        (K := K) hSaddle (u := u) (v := v) hFinite
  have hwBot' : Bifunction.reflectedDirectionalDerivative K u v w = (⊥ : EReal) := by
    rw [hphiEq]
    exact hwBot
  have hwTop' : Bifunction.reflectedDirectionalDerivative K u v (-w) = (⊤ : EReal) := by
    rw [hphiEq]
    exact hwTop
  refine ⟨w, ?_, ?_⟩
  · have hEq :
        -sInf {L : EReal | HasDirectionalLimit K u v (-(-w)) 0 L} = (⊤ : EReal) := by
      exact hwTop'
    simpa using hEq
  · have hEq :
        -sInf {L : EReal | HasDirectionalLimit K u v (-w) 0 L} = (⊥ : EReal) := by
      exact hwBot'
    simpa using hEq

/-- if `∂₁ K(u, v)` is empty, then some first direction has
directional-derivative infimum `⊥` while the pairing infimum over `∂₁ K(u, v)` is `⊤`. -/
lemma exists_bot_limit_top_pairing_of_empty
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hSaddle : ∀ b, ConvexFunction (fun a => -K a b))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hpartialEmpty : firstSupergradients K u v = ∅) :
    ∃ u' : Fin m → ℝ,
      sInf {L : EReal | HasDirectionalLimit K u v u' 0 L} = (⊥ : EReal) ∧
        sInf
          ((fun uStar : Fin m → ℝ =>
              (((∑ i : Fin m, uStar i * u' i) : ℝ) : EReal)) ''
            firstSupergradients K u v) = (⊤ : EReal) := by
  rcases
      exists_opposite_infinite_limits_of_empty
        (K := K) hSaddle (u := u) (v := v) hFinite hpartialEmpty with
    ⟨u', hu'bot, _⟩
  refine ⟨u', hu'bot, ?_⟩
  exact
    pairingInf_eq_top_of_empty
      (K := K) (u := u) (v := v) (u' := u') hpartialEmpty

/-- if `∂₁ K(u, v)` is empty, then the textbook formula fails in a first
direction where the directional-derivative infimum is `⊥` while the pairing infimum is still `⊤`.
-/
lemma exists_failure_of_empty_via_infiniteDerivative
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hSaddle : ∀ b, ConvexFunction (fun a => -K a b))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hpartialEmpty : firstSupergradients K u v = ∅) :
    ∃ u' : Fin m → ℝ,
      sInf {L : EReal | HasDirectionalLimit K u v u' 0 L} ≠
        sInf
          ((fun uStar : Fin m → ℝ =>
              (((∑ i : Fin m, uStar i * u' i) : ℝ) : EReal)) ''
            firstSupergradients K u v) := by
  rcases
      exists_bot_limit_top_pairing_of_empty
        (K := K) hSaddle (u := u) (v := v) hFinite hpartialEmpty with
    ⟨u', hu'bot, hu'top⟩
  refine ⟨u', ?_⟩
  rw [hu'bot, hu'top]
  simp

/-- if the textbook formula held for every first direction at a finite
base point, then the first partial subdifferential would have to be nonempty. -/
lemma firstSupergradients_nonempty_of_all_formula
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hFormula : ∀ u' : Fin m → ℝ,
      sInf {L : EReal | HasDirectionalLimit K u v u' 0 L} =
        sInf
          ((fun uStar : Fin m → ℝ =>
              (((∑ i : Fin m, uStar i * u' i) : ℝ) : EReal)) ''
            firstSupergradients K u v)) :
    Set.Nonempty (firstSupergradients K u v) := by
  by_contra hPartialNonempty
  rw [Set.not_nonempty_iff_eq_empty] at hPartialNonempty
  exact
    not_forall_formula_of_empty
      (K := K) (u := u) (v := v) hFinite hPartialNonempty hFormula

/-- once the remaining nonempty-unbounded branch is excluded, any
all-directions instance of the textbook formula already forces the corrected nonempty-bounded
branch hypothesis. -/
lemma firstSupergradients_bounded_of_formula_and_exclusion
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hNoNonemptyUnbounded :
      ¬ (Set.Nonempty (firstSupergradients K u v) ∧
          ¬ Bornology.IsBounded (firstSupergradients K u v)))
    (hFormula : ∀ u' : Fin m → ℝ,
      sInf {L : EReal | HasDirectionalLimit K u v u' 0 L} =
        sInf
          ((fun uStar : Fin m → ℝ =>
              (((∑ i : Fin m, uStar i * u' i) : ℝ) : EReal)) ''
            firstSupergradients K u v)) :
    Set.Nonempty (firstSupergradients K u v) ∧
      Bornology.IsBounded (firstSupergradients K u v) := by
  have hNonempty :
      Set.Nonempty (firstSupergradients K u v) :=
    firstSupergradients_nonempty_of_all_formula
      (K := K) (u := u) (v := v) hFinite hFormula
  by_cases hBounded : Bornology.IsBounded (firstSupergradients K u v)
  · -- If the partial subdifferential is bounded, we are already in the corrected good branch.
    exact ⟨hNonempty, hBounded⟩
  · -- Otherwise we would land in the excluded nonempty-unbounded remainder.
    exact False.elim (hNoNonemptyUnbounded ⟨hNonempty, hBounded⟩)

/-- on the bad branch, if the remaining nonempty-unbounded alternative
is also excluded, then the full all-directions formula already fails. -/
lemma not_all_formula_of_bad_without_unbounded
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hBad :
      ¬ (Set.Nonempty (firstSupergradients K u v) ∧
          Bornology.IsBounded (firstSupergradients K u v)))
    (hNoRemaining :
      ¬ (Set.Nonempty (firstSupergradients K u v) ∧
          ¬ Bornology.IsBounded (firstSupergradients K u v))) :
    ¬ ∀ u' : Fin m → ℝ,
      sInf {L : EReal | HasDirectionalLimit K u v u' 0 L} =
        sInf
          ((fun uStar : Fin m → ℝ =>
              (((∑ i : Fin m, uStar i * u' i) : ℝ) : EReal)) ''
            firstSupergradients K u v) := by
  rcases empty_or_nonempty_unbounded (K := K) (u := u) (v := v) hBad with
    hEmpty | hRemaining
  · -- If the bad branch is actually the empty branch, the zero direction already refutes the
    exact
      not_forall_formula_of_empty
        (K := K) (u := u) (v := v) hFinite hEmpty
  · -- Otherwise we have reached exactly the nonempty-unbounded alternative that was excluded.
    exact False.elim (hNoRemaining hRemaining)

/-- if the full all-directions formula held on the bad branch, the bad
branch would necessarily collapse to the nonempty-unbounded alternative. -/
lemma nonempty_unbounded_of_bad_and_formula
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hBad :
      ¬ (Set.Nonempty (firstSupergradients K u v) ∧
          Bornology.IsBounded (firstSupergradients K u v)))
    (hFormula : ∀ u' : Fin m → ℝ,
      sInf {L : EReal | HasDirectionalLimit K u v u' 0 L} =
        sInf
          ((fun uStar : Fin m → ℝ =>
              (((∑ i : Fin m, uStar i * u' i) : ℝ) : EReal)) ''
            firstSupergradients K u v)) :
    Set.Nonempty (firstSupergradients K u v) ∧
      ¬ Bornology.IsBounded (firstSupergradients K u v) := by
  by_contra hNoRemaining
  exact
    (not_all_formula_of_bad_without_unbounded
      (K := K) (u := u) (v := v) hFinite hBad hNoRemaining) hFormula

/-- on the bad branch, either the empty-partial obstruction already
produces a concrete counterexample direction to the textbook formula, or the only remaining case
is the nonempty-unbounded branch. -/
lemma exists_failure_or_nonempty_unbounded
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hSaddle : ∀ b, ConvexFunction (fun a => -K a b))
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hBad :
      ¬ (Set.Nonempty (firstSupergradients K u v) ∧
          Bornology.IsBounded (firstSupergradients K u v))) :
    (∃ u' : Fin m → ℝ,
      sInf {L : EReal | HasDirectionalLimit K u v u' 0 L} ≠
        sInf
          ((fun uStar : Fin m → ℝ =>
              (((∑ i : Fin m, uStar i * u' i) : ℝ) : EReal)) ''
            firstSupergradients K u v)) ∨
      (Set.Nonempty (firstSupergradients K u v) ∧
        ¬ Bornology.IsBounded (firstSupergradients K u v)) := by
  rcases empty_or_nonempty_unbounded (K := K) (u := u) (v := v) hBad with
    hEmpty | hRemaining
  · left
    exact
      exists_failure_of_empty_via_infiniteDerivative
        (K := K) hSaddle (u := u) (v := v) hFinite hEmpty
  · right
    exact hRemaining




end Bifunction
