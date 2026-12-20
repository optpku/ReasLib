/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SupportFunction.FiniteConvolution
public import ReasLib.Analysis.Convex.Conjugate.FamilySupremum
public import ReasLib.Analysis.Convex.ExtendedIndicator.Intersection
public import ReasLib.Analysis.Convex.AffineFunction

/-!
# Support functions of unions and intersections

The support function of the convex hull of a union is the pointwise supremum
of the individual support functions. For a nonempty family of nonempty convex
sets, the support of the intersection of their closures is the closure of
the convex hull of their support functions. A common point of the closures
gives a linear minorant for that convex hull and ensures it is proper.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 16.
-/

public section

open scoped Matrix

/-- Support function of the convex hull of a union as a supremum of support functions. -/
lemma SupportFunction.coordinate_convexHull_iUnion {n : ℕ} {ι : Sort _}
    (C : ι → Set (Fin n → ℝ)) :
    coordinate (convexHull ℝ (⋃ i, C i)) =
      fun xStar ↦ sSup (Set.range fun i ↦ coordinate (C i) xStar) := by
  funext p
  have h : coordinate (convexHull ℝ (⋃ i, C i)) p = coordinate (⋃ i, C i) p :=
    support_function_convexHull_dual_apply _ _
  rw [h]
  apply le_antisymm
  · rw [coordinate_apply]
    apply sSup_le
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact (coe_dotProduct_le_coordinate hi).trans (le_sSup ⟨i, rfl⟩)
  · apply sSup_le
    rintro _ ⟨i, rfl⟩
    exact coordinate_mono (Set.subset_iUnion C i) p

/-- Support function of the intersection of closures as a convex hull closure. -/
lemma SupportFunction.coordinate_iInter_closures_eq_closure_hull
    {n : ℕ} {ι : Sort _} [Nonempty ι] (C : ι → Set (Fin n → ℝ))
    (hC : ∀ i, Convex ℝ (C i)) (hCne : ∀ i, (C i).Nonempty) :
    coordinate (⋂ i, closure (C i)) =
      convexFunctionClosure (convexHullFunctionFamily fun i ↦ coordinate (C i)) := by
  have h := ERealConvex.conjugate_sSup_closures (fun i ↦ extendedIndicator (C i))
    (fun i ↦ properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty (hC i) (hCne i))
  have hc (i) := convexFunctionClosure_extendedIndicator (C i) (hC i) (hCne i)
  simpa only [hc, sSup_range_extendedIndicator_eq_extendedIndicator_iInter,
    ERealConvex.fenchelConjugate_extendedIndicator_eq_coordinate] using h

/-- A common point in the intersection of closures yields a proper convex hull of support
functions with a finite `≤ 1` sublevel. -/
lemma SupportFunction.proper_hull_of_common_closure_point
    {n : ℕ} {ι : Sort _} [Nonempty ι] (C : ι → Set (Fin n → ℝ))
    (hC : ∀ i, Convex ℝ (C i)) (hInter : (⋂ i, closure (C i)).Nonempty) :
    let g : ι → (Fin n → ℝ) → EReal := fun i ↦ coordinate (C i)
    let h := convexHullFunctionFamily g
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h ∧
      iInf (fun xStar ↦ h xStar) < (1 : EReal) := by
  classical
  rcases hInter with ⟨x0, hx0⟩
  have hx0i : ∀ i, x0 ∈ closure (C i) := by
    intro i
    exact (Set.mem_iInter.1 hx0 i)
  have hCne : ∀ i, (C i).Nonempty := by
    intro i
    by_contra hne
    have hCi : C i = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    have : x0 ∈ closure (C i) := hx0i i
    simp [hCi] at this
  let g : ι → (Fin n → ℝ) → EReal := fun i ↦ coordinate (C i)
  let h := convexHullFunctionFamily g
  have hminor := convexHullFunctionFamily_greatest_convex_minorant (f := g)
  have hconv : ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h := by
    simpa [h] using hminor.1
  have hle : ∀ i, h ≤ g i := by
    intro i
    simpa [h] using hminor.2.1 i
  let l : (Fin n → ℝ) → EReal := fun xStar ↦ ((dotProduct x0 xStar : ℝ) : EReal)
  have hlconv : ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) l := by
    have hlin :=
      convexFunctionOn_dotProduct_sub_const (b := x0) (μ := (0 : ℝ))
    simpa [l, dotProduct_comm] using hlin
  have hlle : ∀ i, l ≤ g i := by
    intro i p
    simpa only [g, l, coordinate_closure] using
      (coe_dotProduct_le_coordinate (p := p) (hx0i i))
  have hlin_le_h : l ≤ h := by
    have hgreat := hminor.2.2 (h := l) hlconv hlle
    simpa [h] using hgreat
  have hbot : ∀ xStar, h xStar ≠ (⊥ : EReal) := by
    intro xStar hbot
    have hlebot : l xStar ≤ (⊥ : EReal) := by
      simpa [hbot] using hlin_le_h xStar
    have hlebot' : l xStar = (⊥ : EReal) := (le_bot_iff).1 hlebot
    exact (EReal.coe_ne_bot (dotProduct x0 xStar)) hlebot'
  have h0le : h (0 : Fin n → ℝ) ≤ (0 : EReal) := by
    obtain ⟨i0⟩ := (inferInstance : Nonempty ι)
    have hgi0 : g i0 (0 : Fin n → ℝ) = (0 : EReal) := by
      exact coordinate_zero_of_nonempty (hCne i0)
    have hle0 : h (0 : Fin n → ℝ) ≤ g i0 (0 : Fin n → ℝ) := (hle i0) _
    simpa [hgi0] using hle0
  have hne : Set.Nonempty (epigraph (Set.univ : Set (Fin n → ℝ)) h) := by
    refine ⟨((0 : Fin n → ℝ), (0 : ℝ)), ?_⟩
    simpa [mem_epigraph_univ_iff] using h0le
  have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h := by
    refine ⟨hconv, hne, ?_⟩
    intro xStar _
    exact hbot xStar
  have hInf : iInf (fun xStar ↦ h xStar) < (1 : EReal) := by
    have hInf_le : iInf (fun xStar ↦ h xStar) ≤ h (0 : Fin n → ℝ) := by
      exact iInf_le _ _
    have h0lt : h (0 : Fin n → ℝ) < (1 : EReal) := by
      have hlt : (0 : EReal) < (1 : EReal) := by simp
      exact lt_of_le_of_lt h0le hlt
    exact lt_of_le_of_lt hInf_le h0lt
  exact ⟨hproper, hInf⟩
