/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SaddleConjugateSupport
public import ReasLib.Analysis.Convex.Bifunction.SaddleDuality
public import ReasLib.Analysis.Convex.RecessionFunction
public import ReasLib.Analysis.Convex.SaddleDomain
public import ReasLib.Analysis.Convex.SupportFunction.Separation

/-!
# Slice recession functions and saddle minimax values

When the effective domains of the relevant slices agree with the coordinate
domains, increment formulas for the supports of the lower saddle conjugate
domains can be rewritten as suprema of slice recession functions. The first
coordinate uses negated slices and evaluates the support in the reflected
direction.

Under these support formulas, a nonempty convex conjugate domain contains
zero in its interior exactly when every nonzero direction has positive
recession value in some slice indexed by the relative interior of the other
coordinate domain. If the conjugates agree at zero whenever zero belongs to
the relative interior of either conjugate domain, either slice criterion
gives equality of minimax and maximin. Together the two criteria give a
finite common value.
-/

@[expose] public section

namespace Bifunction

variable {m n : ℕ}

/-- The supremum of second-coordinate increments at zero is zero when both index sets
are nonempty. -/
theorem secondIncrements_zero (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hFirst : (intrinsicInterior ℝ (saddleFirstDomain K)).Nonempty)
    (hSecond : (saddleSecondDomain K).Nonempty) :
    (⨆ u : intrinsicInterior ℝ (saddleFirstDomain K),
      ⨆ v : saddleSecondDomain K, K u.1 (v.1 + (0 : Fin n → ℝ)) - K u.1 v.1) = 0 := by
  obtain ⟨u, hu⟩ := hFirst
  obtain ⟨v, hv⟩ := hSecond
  have hPoint (u : intrinsicInterior ℝ (saddleFirstDomain K)) (v : saddleSecondDomain K) :
      K u.1 (v.1 + (0 : Fin n → ℝ)) - K u.1 v.1 = 0 := by
    have hu' : u.1 ∈ saddleFirstDomain K := intrinsicInterior_subset u.2
    rw [add_zero]
    exact EReal.sub_self (mem_saddleSecondDomain.mp v.2 u.1).ne
      (mem_saddleFirstDomain.mp hu' v.1).ne'
  exact le_antisymm (iSup_le fun a ↦ iSup_le fun b ↦ (hPoint a b).le)
    (le_iSup_of_le ⟨u, hu⟩ (le_iSup_of_le ⟨v, hv⟩ (hPoint ⟨u, hu⟩ ⟨v, hv⟩).ge))

/-- The infimum of first-coordinate increments at zero is zero when both index sets
are nonempty. -/
theorem firstIncrements_zero (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hSecond : (intrinsicInterior ℝ (saddleSecondDomain K)).Nonempty)
    (hFirst : (saddleFirstDomain K).Nonempty) :
    (⨅ v : intrinsicInterior ℝ (saddleSecondDomain K),
      ⨅ u : saddleFirstDomain K, K (u.1 + (0 : Fin m → ℝ)) v.1 - K u.1 v.1) = 0 := by
  obtain ⟨v, hv⟩ := hSecond
  obtain ⟨u, hu⟩ := hFirst
  have hPoint (v : intrinsicInterior ℝ (saddleSecondDomain K)) (u : saddleFirstDomain K) :
      K (u.1 + (0 : Fin m → ℝ)) v.1 - K u.1 v.1 = 0 := by
    have hv' : v.1 ∈ saddleSecondDomain K := intrinsicInterior_subset v.2
    rw [add_zero]
    exact EReal.sub_self (mem_saddleSecondDomain.mp hv' u.1).ne
      (mem_saddleFirstDomain.mp u.2 v.1).ne'
  exact le_antisymm
    (iInf_le_of_le ⟨v, hv⟩ (iInf_le_of_le ⟨u, hu⟩ (hPoint ⟨v, hv⟩ ⟨u, hu⟩).le))
    (le_iInf fun b ↦ le_iInf fun a ↦ (hPoint b a).ge)

/-- If the effective domain of a second slice is the second saddle domain, its increment
supremum over that domain is the slice recession function. -/
theorem secondSliceSup_eq_recession (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u : Fin m → ℝ) (hDomain : effective_domain (K u) = saddleSecondDomain K)
    (w : Fin n → ℝ) :
    (⨆ v : saddleSecondDomain K, K u (v.1 + w) - K u v.1) = recessionFunctionEReal (K u) w := by
  rw [recessionFunctionEReal, hDomain, ← sSup_range]
  congr 1
  ext r
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.1, v.2, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩

/-- If the effective domain of a negated first slice is the first saddle domain, the
increment infimum is the negative recession function of that negated slice. -/
theorem firstSliceInf_eq_neg_recession (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    {v : Fin n → ℝ} (hv : v ∈ saddleSecondDomain K)
    (hDomain : effective_domain (fun u ↦ -K u v) = saddleFirstDomain K) (z : Fin m → ℝ) :
    (⨅ u : saddleFirstDomain K, K (u.1 + z) v - K u.1 v) =
      -recessionFunctionEReal (fun u ↦ -K u v) z := by
  rw [← EReal.neg_iSup_neg]
  apply congrArg Neg.neg
  calc
    _ = ⨆ u : saddleFirstDomain K, -K (u.1 + z) v - -K u.1 v := by
      refine iSup_congr fun u ↦ ?_
      have hBot := (mem_saddleFirstDomain.mp u.2 v).ne'
      have hTop := (mem_saddleSecondDomain.mp hv u.1).ne
      simpa only [sub_eq_add_neg, neg_neg] using
        (EReal.neg_sub (x := K (u.1 + z) v) (y := K u.1 v) (Or.inr hBot) (Or.inr hTop))
    _ = _ := by
      rw [recessionFunctionEReal, hDomain, ← sSup_range]
      congr 1
      ext r
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨u.1, u.2, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, hu⟩, rfl⟩

/-- A second-domain increment support identity becomes a supremum of relative-interior
slice recession values when each slice has the second saddle domain. -/
theorem support_secondDual_eq_iSup_sliceRecession
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hDomain : ∀ u ∈ intrinsicInterior ℝ (saddleFirstDomain K),
      effective_domain (K u) = saddleSecondDomain K) (w : Fin n → ℝ)
    (hSupport : SupportFunction.coordinate (saddleSecondDomain (lowerSaddleConjugate K)) w =
      ⨆ u : intrinsicInterior ℝ (saddleFirstDomain K),
        ⨆ v : saddleSecondDomain K, K u.1 (v.1 + w) - K u.1 v.1) :
    SupportFunction.coordinate (saddleSecondDomain (lowerSaddleConjugate K)) w =
      ⨆ u : intrinsicInterior ℝ (saddleFirstDomain K), recessionFunctionEReal (K u.1) w := by
  rw [hSupport]
  exact iSup_congr fun u ↦ secondSliceSup_eq_recession K u.1 (hDomain u.1 u.2) w

/-- A signed first-domain increment support identity becomes a supremum of recession
values of the negated relative-interior slices when each has the first saddle domain. -/
theorem support_firstDual_neg_eq_iSup_sliceRecession
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hDomain : ∀ v ∈ intrinsicInterior ℝ (saddleSecondDomain K),
      effective_domain (fun u ↦ -K u v) = saddleFirstDomain K) (z : Fin m → ℝ)
    (hSupport : -SupportFunction.coordinate (saddleFirstDomain (lowerSaddleConjugate K)) (-z) =
      ⨅ v : intrinsicInterior ℝ (saddleSecondDomain K),
        ⨅ u : saddleFirstDomain K, K (u.1 + z) v.1 - K u.1 v.1) :
    SupportFunction.coordinate (saddleFirstDomain (lowerSaddleConjugate K)) (-z) =
      ⨆ v : intrinsicInterior ℝ (saddleSecondDomain K),
        recessionFunctionEReal (fun u ↦ -K u v.1) z := by
  have hSlices :
      (⨅ v : intrinsicInterior ℝ (saddleSecondDomain K),
        ⨅ u : saddleFirstDomain K, K (u.1 + z) v.1 - K u.1 v.1) =
      ⨅ v : intrinsicInterior ℝ (saddleSecondDomain K),
        -recessionFunctionEReal (fun u ↦ -K u v.1) z :=
    iInf_congr fun v ↦ firstSliceInf_eq_neg_recession K (intrinsicInterior_subset v.2)
      (hDomain v.1 v.2) z
  simpa only [neg_neg, EReal.neg_iInf_neg] using congrArg Neg.neg (hSupport.trans hSlices)

/-- Under the two relative-interior recession support laws, the origin is interior
to either nonempty convex lower-conjugate domain exactly when every nonzero direction
has positive recession value in some slice of the corresponding family. -/
theorem zero_mem_interior_dualDomains_iff
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hFirstConvex : Convex ℝ (saddleFirstDomain (lowerSaddleConjugate K)))
    (hSecondConvex : Convex ℝ (saddleSecondDomain (lowerSaddleConjugate K)))
    (hFirstNonempty : (saddleFirstDomain (lowerSaddleConjugate K)).Nonempty)
    (hSecondNonempty : (saddleSecondDomain (lowerSaddleConjugate K)).Nonempty)
    (hSecond : ∀ w, SupportFunction.coordinate (saddleSecondDomain (lowerSaddleConjugate K)) w =
      ⨆ u : intrinsicInterior ℝ (saddleFirstDomain K), recessionFunctionEReal (K u.1) w)
    (hFirst : ∀ z, SupportFunction.coordinate (saddleFirstDomain (lowerSaddleConjugate K)) (-z) =
      ⨆ v : intrinsicInterior ℝ (saddleSecondDomain K), recessionFunctionEReal (fun u ↦ -K u v.1) z) :
    ((0 : Fin n → ℝ) ∈ interior (saddleSecondDomain (lowerSaddleConjugate K)) ↔
      ∀ w : Fin n → ℝ, w ≠ 0 → ∃ u : intrinsicInterior ℝ (saddleFirstDomain K),
        0 < recessionFunctionEReal (K u.1) w) ∧
    ((0 : Fin m → ℝ) ∈ interior (saddleFirstDomain (lowerSaddleConjugate K)) ↔
      ∀ z : Fin m → ℝ, z ≠ 0 → ∃ v : intrinsicInterior ℝ (saddleSecondDomain K),
        0 < recessionFunctionEReal (fun u ↦ -K u v.1) z) := by
  rw [SupportFunction.zero_mem_interior_iff_coordinate_pos _ hSecondConvex hSecondNonempty,
    SupportFunction.zero_mem_interior_iff_coordinate_pos _ hFirstConvex hFirstNonempty]
  constructor
  · simp only [hSecond, lt_iSup_iff]
  · constructor
    · intro h z hz
      have hPos := h (-z) (by simpa only [neg_ne_zero] using hz)
      rw [hFirst] at hPos
      exact lt_iSup_iff.mp hPos
    · intro h z hz
      have hPos := lt_iSup_iff.mpr (h (-z) (by simpa only [neg_ne_zero] using hz))
      rw [← neg_neg z, hFirst]
      exact hPos

/-- Suppose positive recession in some second slice at a relative-interior first coordinate,
for every nonzero direction, puts zero in the interior of the second lower-conjugate domain.
Then this slice criterion also puts zero in the relative interior of that domain. -/
theorem zero_mem_ri_secondDual_of_noCommonRecession
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hInterior : (∀ w : Fin n → ℝ, w ≠ 0 →
      ∃ u : intrinsicInterior ℝ (saddleFirstDomain K), 0 < recessionFunctionEReal (K u.1) w) →
      0 ∈ interior (saddleSecondDomain (lowerSaddleConjugate K)))
    (hSecond : ∀ w : Fin n → ℝ, w ≠ 0 →
      ∃ u : intrinsicInterior ℝ (saddleFirstDomain K), 0 < recessionFunctionEReal (K u.1) w) :
    0 ∈ intrinsicInterior ℝ (saddleSecondDomain (lowerSaddleConjugate K)) :=
  interior_subset_intrinsicInterior (hInterior hSecond)

/-- Suppose positive recession in some negated first slice at a relative-interior second
coordinate, for every nonzero direction, puts zero in the interior of the first lower-conjugate
domain. Then this slice criterion also puts zero in the relative interior of that domain. -/
theorem zero_mem_ri_firstDual_of_noCommonRecession
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hInterior : (∀ z : Fin m → ℝ, z ≠ 0 →
      ∃ v : intrinsicInterior ℝ (saddleSecondDomain K),
        0 < recessionFunctionEReal (fun u ↦ -K u v.1) z) →
      0 ∈ interior (saddleFirstDomain (lowerSaddleConjugate K)))
    (hFirst : ∀ z : Fin m → ℝ, z ≠ 0 →
      ∃ v : intrinsicInterior ℝ (saddleSecondDomain K),
        0 < recessionFunctionEReal (fun u ↦ -K u v.1) z) :
    0 ∈ intrinsicInterior ℝ (saddleFirstDomain (lowerSaddleConjugate K)) :=
  interior_subset_intrinsicInterior (hInterior hFirst)

/-- Suppose each slice recession criterion puts zero in the interior of its lower-conjugate
domain, and the two conjugates agree at zero when either relative-interior membership holds.
Either slice criterion then gives equality of minimax and maximin, and both give a finite
common value. -/
theorem minimax_eq_maximin_of_noCommonRecession
    (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hSecondInterior : (∀ w : Fin n → ℝ, w ≠ 0 →
      ∃ u : intrinsicInterior ℝ (saddleFirstDomain K), 0 < recessionFunctionEReal (K u.1) w) →
      0 ∈ interior (saddleSecondDomain (lowerSaddleConjugate K)))
    (hFirstInterior : (∀ z : Fin m → ℝ, z ≠ 0 →
      ∃ v : intrinsicInterior ℝ (saddleSecondDomain K),
        0 < recessionFunctionEReal (fun u ↦ -K u v.1) z) →
      0 ∈ interior (saddleFirstDomain (lowerSaddleConjugate K)))
    (hAgree :
      (0 ∈ intrinsicInterior ℝ (saddleFirstDomain (lowerSaddleConjugate K)) ∨
        0 ∈ intrinsicInterior ℝ (saddleSecondDomain (lowerSaddleConjugate K))) →
      lowerSaddleConjugate K 0 0 = upperSaddleConjugate K 0 0) :
    let Second := ∀ w : Fin n → ℝ, w ≠ 0 →
      ∃ u : intrinsicInterior ℝ (saddleFirstDomain K), 0 < recessionFunctionEReal (K u.1) w
    let First := ∀ z : Fin m → ℝ, z ≠ 0 →
      ∃ v : intrinsicInterior ℝ (saddleSecondDomain K),
        0 < recessionFunctionEReal (fun u ↦ -K u v.1) z
    (Second ∨ First) →
      minimaxValue K = maximinValue K ∧
        (Second ∧ First → minimaxValue K ≠ ⊤ ∧ minimaxValue K ≠ ⊥) := by
  dsimp only
  intro hEither
  have hFirst := zero_mem_ri_firstDual_of_noCommonRecession K hFirstInterior
  have hSecond := zero_mem_ri_secondDual_of_noCommonRecession K hSecondInterior
  have hMinimax := minimax_eq_maximin_of_zero_mem_ri K hAgree
    ((hEither.imp hSecond hFirst).symm)
  exact ⟨hMinimax.1, fun hBoth ↦ hMinimax.2 ⟨hFirst hBoth.2, hSecond hBoth.1⟩⟩

end Bifunction
