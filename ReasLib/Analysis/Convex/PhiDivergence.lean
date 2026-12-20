/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.HilbertSum.Finite
public import ReasLib.Analysis.Convex.Perspective.Closed
public import ReasLib.Analysis.Normed.Lp.CoordinatePair
import ReasLib.Analysis.Convex.RecessionFunction.Supercoercive
import ReasLib.Data.EReal.FiniteSum

/-!
# Coordinatewise φ-divergence

The finite-dimensional `φ`-divergence sums the closed perspective of the
scalar generator `φ` over pairs of coordinates, using the second coordinate
in each pair as the scale. Positive scales give terms `yᵢ * φ (xᵢ / yᵢ)`,
zero scales give recession terms, and any negative scale forces the value
`⊤`. For a supercoercive generator, the zero-scale terms are zero precisely
when the corresponding first coordinates vanish and are `⊤` otherwise.

A proper lower semicontinuous convex generator gives a divergence that
is itself proper, lower semicontinuous, and jointly convex.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 9.
-/

@[expose] public section

open scoped BigOperators

namespace ERealFunction

/-- The negative-coordinate index set of the second argument in the finite-dimensional
`φ`-divergence. -/
noncomputable def negativeScaleIndices {N : ℕ} (y : Fin N → ℝ) :
    Finset (Fin N) :=
  Finset.univ.filter fun i ↦ y i < 0

/-- The zero-coordinate index set of the second argument in the finite-dimensional
`φ`-divergence. -/
noncomputable def zeroScaleIndices {N : ℕ} (y : Fin N → ℝ) :
    Finset (Fin N) :=
  Finset.univ.filter fun i ↦ y i = 0

/-- The positive-coordinate index set of the second argument in the finite-dimensional
`φ`-divergence. -/
noncomputable def positiveScaleIndices {N : ℕ} (y : Fin N → ℝ) :
    Finset (Fin N) :=
  Finset.univ.filter fun i ↦ 0 < y i

/-- The finite-dimensional `φ`-divergence for a generator with nonempty effective domain
is the finite direct sum of the scalar closed perspective evaluated at the swapped coordinate
pairs `(y i, x i)`. -/
noncomputable def coordinatePhiDivergence (N : ℕ) (φ : ℝ → Set.Ioi (⊥ : EReal))
    (hdom : (effectiveDomain φ).Nonempty) :
    ((Fin N → ℝ) × (Fin N → ℝ)) → Set.Ioi (⊥ : EReal) :=
  directSumFunction (fun _ : Fin N ↦ closedPerspective φ hdom) ∘
    fun p ↦ Equiv.lpPiLp.symm (WithLp.toLp 2 fun i ↦ (p.2 i, p.1 i))

/-- The coordinate `φ`-divergence is the finite direct sum of scalar closed perspectives
precomposed with the continuous linear equivalence of swapped coordinate pairs. -/
theorem coordinatePhiDivergence_eq_directSum_comp (N : ℕ)
    (φ : ℝ → Set.Ioi (⊥ : EReal)) (hdom : (effectiveDomain φ).Nonempty) :
    coordinatePhiDivergence N φ hdom =
      directSumFunction (fun _ : Fin N ↦ closedPerspective φ hdom) ∘
        lp.swappedCoordinatePairEquiv N := by
  funext p
  apply congrArg (directSumFunction (fun _ : Fin N ↦ closedPerspective φ hdom))
  apply lp.ext
  funext i
  exact (lp.swappedCoordinatePairEquiv_apply N p i).symm

/-- The extended-real value of the coordinate `φ`-divergence is the sum of scalar closed
perspectives at the swapped coordinate pairs. -/
@[simp] theorem coordinatePhiDivergence_apply (N : ℕ) (φ : ℝ → Set.Ioi (⊥ : EReal))
    (hdom : (effectiveDomain φ).Nonempty) (p : (Fin N → ℝ) × (Fin N → ℝ)) :
    (coordinatePhiDivergence N φ hdom p : EReal) =
      ∑ i, (closedPerspective φ hdom (p.2 i, p.1 i) : EReal) := by
  rw [coordinatePhiDivergence_eq_directSum_comp]
  simp only [Function.comp_apply, directSumFunction_apply, lp.swappedCoordinatePairEquiv_apply]

/-- The finite-dimensional `φ`-divergence sums recession terms at zero scales and
perspective terms at positive scales when all scales are nonnegative. Any negative
scale forces the value to be `⊤`. -/
theorem coordinatePhiDivergence_eq_sign_split (N : ℕ)
    (φ : ℝ → Set.Ioi (⊥ : EReal)) (hdom : (effectiveDomain φ).Nonempty)
    (x y : Fin N → ℝ) :
    (coordinatePhiDivergence N φ hdom (x, y) : EReal) =
      if negativeScaleIndices y = ∅ then
        (∑ i ∈ zeroScaleIndices y,
          (recession φ hdom (x i) : EReal)) +
        (∑ i ∈ positiveScaleIndices y,
          (y i : EReal) * (φ (x i / y i) : EReal))
      else
        ⊤ := by
  by_cases hneg : negativeScaleIndices y = ∅
  · -- With no negative coordinates, each summand is either the recession term or the positive
    -- perspective term, so split the finite sum according to the zero coordinates.
    rw [ite_eq_left hneg, coordinatePhiDivergence_apply]
    simp only [closedPerspective_coe]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ y i = 0)
      (fun i ↦ closedPerspectiveEReal φ hdom (y i, x i))]
    have hpos_filter :
        Finset.univ.filter (fun i : Fin N ↦ ¬ y i = 0) =
          positiveScaleIndices y := by
      ext i
      constructor
      · intro hi
        have hi_ne : y i ≠ 0 := by
          simpa using hi
        have hnotneg : ¬ y i < 0 := by
          intro hy_neg
          have hi_neg : i ∈ negativeScaleIndices y := by
            simp [negativeScaleIndices, hy_neg]
          rw [hneg] at hi_neg
          simp at hi_neg
        have hy_nonneg : 0 ≤ y i := le_of_not_gt hnotneg
        have hy_pos : 0 < y i := lt_of_le_of_ne hy_nonneg (Ne.symm hi_ne)
        simp [positiveScaleIndices, hy_pos]
      · intro hi
        have hy_pos : 0 < y i := by
          simpa [positiveScaleIndices] using hi
        have hi_ne : y i ≠ 0 := ne_of_gt hy_pos
        simp [hi_ne]
    have hzero_sum :
        ∑ i ∈ zeroScaleIndices y,
            closedPerspectiveEReal φ hdom (y i, x i) =
          ∑ i ∈ zeroScaleIndices y,
            (recession φ hdom (x i) : EReal) := by
      -- On the zero slice, each scalar closed perspective is exactly the recession function.
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hy_zero : y i = 0 := by
        simpa [zeroScaleIndices] using hi
      rw [hy_zero]
      exact closedPerspectiveEReal_apply_zero φ hdom (x i)
    have hpositive_sum :
        ∑ i ∈ positiveScaleIndices y,
            closedPerspectiveEReal φ hdom (y i, x i) =
          ∑ i ∈ positiveScaleIndices y,
            (y i : EReal) * (φ (x i / y i) : EReal) := by
      -- On strictly positive coordinates, the scalar closed perspective is the usual perspective.
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hy_pos : 0 < y i := by
        simpa [positiveScaleIndices] using hi
      have hy_ne : y i ≠ 0 := ne_of_gt hy_pos
      rw [closedPerspectiveEReal_apply_of_ne_zero (φ := φ) (hdom := hdom) hy_ne,
        perspective_apply_of_pos (fun z : ℝ ↦ (φ z : EReal)) hy_pos]
      simp [div_eq_mul_inv, mul_comm]
    -- Identify the filtered sums with the zero and positive scale index sets.
    simpa [zeroScaleIndices, hpos_filter] using
      congrArg₂ (· + ·) hzero_sum hpositive_sum
  · -- A single negative coordinate already forces one scalar summand to be `⊤`, so the whole
    -- finite sum is `⊤`.
    rw [ite_eq_right hneg, coordinatePhiDivergence_apply]
    simp only [closedPerspective_coe]
    rcases Finset.nonempty_iff_ne_empty.mpr hneg with ⟨i, hi⟩
    have hy_neg : y i < 0 := by
      simpa [negativeScaleIndices] using hi
    have hy_ne : y i ≠ 0 := ne_of_lt hy_neg
    have htop_i : closedPerspectiveEReal φ hdom (y i, x i) = ⊤ := by
      rw [closedPerspectiveEReal_apply_of_ne_zero (φ := φ) (hdom := hdom) hy_ne,
        perspective_apply_of_nonpos (fun z : ℝ ↦ (φ z : EReal)) (le_of_lt hy_neg)]
    exact _root_.sum_eq_top_of_term_top Finset.univ
      (fun j ↦ closedPerspectiveEReal φ hdom (y j, x j)) (Finset.mem_univ i) htop_i
      (fun j _ ↦ (closedPerspectiveEReal_ne_bot φ hdom (y j, x j)).ne')

/-- For a supercoercive scalar generator in `Γ₀(ℝ)`, the recession value is `0` at the
origin and `⊤` in every nonzero direction. -/
private theorem recession_value_eq_if_eq_zero_of_supercoercive
    (φ : ℝ → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(ℝ))
    (hsuper :
      Filter.Tendsto (fun t : ℝ ↦ (φ t : EReal) / ‖t‖)
        (Filter.comap (fun t : ℝ ↦ ‖t‖) Filter.atTop) (nhds (⊤ : EReal)))
    (t : ℝ) :
    (recession φ hφ.2.nonempty t : EReal) = if t = 0 then 0 else ⊤ := by
  -- Evaluate the recession indicator at the scalar `t`.
  have ht :=
    congrFun
      (recession_eq_indicator_zero_of_supercoercive hφ
        ((supercoercive_iff_tendsto_norm_atTop φ.asEReal).mpr hsuper)) t
  by_cases hzero : t = 0
  · subst hzero
    simpa using ht
  · simpa [Set.indicator, hzero] using ht

/-- The sum of the perspective terms at strictly positive scales avoids `⊥` when
the scalar generator takes values in `]−∞,+∞]`. -/
private theorem positive_index_sum_ne_bot
    (N : ℕ) (φ : ℝ → Set.Ioi (⊥ : EReal)) (x y : Fin N → ℝ) :
    (∑ i ∈ positiveScaleIndices y,
      (y i : EReal) * (φ (x i / y i) : EReal)) ≠ ⊥ := by
  refine EReal.finset_sum_ne_bot (positiveScaleIndices y) _ ?_
  intro i hi
  have hyi : 0 < y i := by
    simpa [positiveScaleIndices] using hi
  exact (adjoint_mul_mem_Ioi_bot (y i) hyi (φ (x i / y i))).ne'

/-- For a supercoercive scalar generator `φ ∈ Γ₀(ℝ)`, the coordinate `φ`-divergence
at `(x, y)` equals the sum of the perspective terms at positive coordinates of `y` if
`y` has no negative coordinates and `x` vanishes at each zero coordinate of `y`.
In all other cases the divergence equals `⊤`. -/
theorem coordinatePhiDivergence_eq_of_supercoercive
    (N : ℕ) (φ : ℝ → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(ℝ))
    (hsuper :
      Filter.Tendsto (fun t : ℝ ↦ (φ t : EReal) / ‖t‖)
        (Filter.comap (fun t : ℝ ↦ ‖t‖) Filter.atTop) (nhds (⊤ : EReal)))
    (x y : Fin N → ℝ) :
    (coordinatePhiDivergence N φ hφ.2.nonempty (x, y) : EReal) =
      if negativeScaleIndices y = ∅ ∧
          ∀ i ∈ zeroScaleIndices y, x i = 0 then
        ∑ i ∈ positiveScaleIndices y,
          (y i : EReal) * (φ (x i / y i) : EReal)
      else
        ⊤ := by
  classical
  -- Split by scale so that only the recession terms at zero scales need to be reduced.
  rw [coordinatePhiDivergence_eq_sign_split N φ hφ.2.nonempty x y]
  by_cases hneg : negativeScaleIndices y = ∅
  · rw [ite_eq_left hneg]
    by_cases hall : ∀ i ∈ zeroScaleIndices y, x i = 0
    · -- If every zero coordinate of `y` also has `x i = 0`, all recession terms vanish.
      have hzero_sum :
          (∑ i ∈ zeroScaleIndices y,
            (recession φ hφ.2.nonempty (x i) : EReal)) = 0 := by
        -- Rewrite each recession term to the `if x i = 0 then 0 else ⊤` form and use `hall`.
        refine Finset.sum_eq_zero ?_
        intro i hi
        rw [recession_value_eq_if_eq_zero_of_supercoercive φ hφ hsuper]
        simp [hall i hi]
      -- After the zero slice disappears, the reduced formula is exactly the positive slice.
      rw [ite_eq_left ⟨hneg, hall⟩, hzero_sum, zero_add]
    · -- If one zero coordinate carries a nonzero `x`-coordinate, the zero slice already equals
      -- `⊤`, so the whole divergence is `⊤`.
      have hex :
          ∃ i, i ∈ zeroScaleIndices y ∧ x i ≠ 0 := by
        by_contra hno
        apply hall
        intro j hj
        by_contra hxj
        exact hno ⟨j, hj, hxj⟩
      rcases hex with ⟨i, hi, hxi⟩
      have hzero_term_top :
          (recession φ hφ.2.nonempty (x i) : EReal) = ⊤ := by
        rw [recession_value_eq_if_eq_zero_of_supercoercive φ hφ hsuper]
        simp [hxi]
      have hzero_terms_ne_bot :
          ∀ j ∈ zeroScaleIndices y,
            (recession φ hφ.2.nonempty (x j) : EReal) ≠ ⊥ := by
        intro j hj
        rw [recession_value_eq_if_eq_zero_of_supercoercive φ hφ hsuper]
        by_cases hxj : x j = 0 <;> simp [hxj]
      have hzero_sum_top :
          (∑ j ∈ zeroScaleIndices y,
            (recession φ hφ.2.nonempty (x j) : EReal)) = ⊤ := by
        -- The witness `i` contributes `⊤`, and all recession terms avoid `⊥`.
        exact _root_.sum_eq_top_of_term_top (zeroScaleIndices y)
          (fun j ↦ (recession φ hφ.2.nonempty (x j) : EReal))
          hi hzero_term_top hzero_terms_ne_bot
      have hpositive_ne_bot :
          (∑ i ∈ positiveScaleIndices y,
            (y i : EReal) * (φ (x i / y i) : EReal)) ≠ ⊥ :=
        positive_index_sum_ne_bot N φ x y
      have hreduced_false :
          ¬ (negativeScaleIndices y = ∅ ∧
            ∀ i ∈ zeroScaleIndices y, x i = 0) := by
        intro h
        exact hall h.2
      -- The reduced branch is impossible here, and the explicit formula stays at `⊤`.
      rw [ite_eq_right hreduced_false, hzero_sum_top]
      simpa using EReal.top_add_of_ne_bot hpositive_ne_bot
  · -- A negative scale forces the value to be `⊤` by the sign-split formula.
    have hreduced_false :
        ¬ (negativeScaleIndices y = ∅ ∧
          ∀ i ∈ zeroScaleIndices y, x i = 0) := by
      intro h
      exact hneg h.1
    rw [ite_eq_right hneg, ite_eq_right hreduced_false]

/-- For a scalar generator in `Γ₀(ℝ)`, the finite-dimensional `φ`-divergence obtained by
summing its scalar closed perspective coordinatewise belongs to `Γ₀` on the product
of the two real coordinate spaces. -/
theorem coordinatePhiDivergence_mem_gammaZero (N : ℕ) (φ : ℝ → Set.Ioi (⊥ : EReal))
    (hφ : φ ∈ Γ₀(ℝ)) :
    coordinatePhiDivergence N φ hφ.2.nonempty ∈ Γ₀((Fin N → ℝ) × (Fin N → ℝ)) := by
  rw [coordinatePhiDivergence_eq_directSum_comp]
  refine mem_gammaZero_comp_continuousLinearEquiv ?_ (lp.swappedCoordinatePairEquiv N)
  exact directSumFunction_mem_gammaZero_of_forall_mem_gammaZero
    (fun _ : Fin N ↦ closedPerspective φ hφ.2.nonempty)
    (fun _ ↦ closedPerspective_mem_gammaZero φ hφ)

end ERealFunction
