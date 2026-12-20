/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.SingularSystem.Expansion
import ReasLib.Analysis.InnerProductSpace.HilbertBasis
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Truncating the range inverse of a singular system

Finite sums of inverse coefficients approximate both the kernel-orthogonal inverse image
and its forward image. For an infinite singular system, the initial segments give
contractive approximations with explicit coefficient formulas.
-/

public section

noncomputable section

open Filter
open scoped Topology BigOperators ENNReal

namespace ContinuousLinearMap.SingularSystem

universe u v

variable {H₁ : Type u} {H₂ : Type v}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
variable {K : H₁ →L[ℝ] H₂}

/-- Finite singular heads approximate both
`(K.kerOrthogonalEquivRange.symm g : H₁)` and the corresponding exact datum `g`. -/
theorem exists_rangeInverse_finset_sum
    (S : SingularSystem K) (g : K.range) {η : ℝ} (hη : 0 < η) :
    ∃ F : Finset S.Index,
      ‖(K.kerOrthogonalEquivRange.symm g : H₁) -
          Finset.sum F
            (fun j ↦
              ((inner ℝ (S.leftBasis j : H₂) (g : H₂) / S.singularValue j) •
                (S.rightBasis j : H₁)))‖ ≤ η ∧
        ‖(g : H₂) -
            K (Finset.sum F
              (fun j ↦
                ((inner ℝ (S.leftBasis j : H₂) (g : H₂) / S.singularValue j) •
                  (S.rightBasis j : H₁))))‖ ≤ η := by
  let pinv : H₁ := (K.kerOrthogonalEquivRange.symm g : H₁)
  let f : S.Index → H₁ := fun j ↦
    ((inner ℝ (S.leftBasis j : H₂) (g : H₂) / S.singularValue j) •
      (S.rightBasis j : H₁))
  have hsum : HasSum f pinv := by
    simpa [pinv] using hasSum_rangeInverse S g
  have hmap_pinv : K pinv = (g : H₂) := by
    simpa only [K.kerOrthogonalRangeRestrict_apply, pinv] using
      congrArg (fun y : K.range ↦ (y : H₂)) (K.kerOrthogonalEquivRange_symm_apply g)
  have hsumMap : HasSum (fun j : S.Index ↦ K (f j)) (g : H₂) := by
    -- Map the same partial sums through `K` to approximate the original range datum.
    simpa [f, hmap_pinv] using hsum.mapL K
  have hH1 :
      ∀ᶠ F : Finset S.Index in Filter.atTop,
        ‖Finset.sum F f - pinv‖ < η := by
    -- The partial sums of the pseudoinverse series converge to the canonical inverse image.
    filter_upwards [hsum.eventually (Metric.ball_mem_nhds pinv hη)] with F hF
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hF
  have hH2 :
      ∀ᶠ F : Finset S.Index in Filter.atTop,
        ‖Finset.sum F (fun j ↦ K (f j)) - (g : H₂)‖ < η := by
    -- The mapped partial sums converge to `g`.
    filter_upwards [hsumMap.eventually (Metric.ball_mem_nhds (g : H₂) hη)] with F hF
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hF
  rcases Filter.mem_atTop_sets.1 (hH1.and hH2) with ⟨F, hF⟩
  refine ⟨F, ?_⟩
  specialize hF F le_rfl
  rcases hF with ⟨hF1, hF2⟩
  constructor
  · change ‖pinv - Finset.sum F f‖ ≤ η
    have hF1' := hF1.le
    rwa [norm_sub_rev] at hF1'
  · change ‖(g : H₂) - K (Finset.sum F f)‖ ≤ η
    simpa [f, map_sum, norm_sub_rev] using hF2.le

/-- Finite singular-head approximations can be kept inside `K.kerᗮ`
with explicit finite support in the right basis. -/
theorem exists_finitelySupported_rangeInverse_approx
    (S : SingularSystem K) (g : K.range) {η : ℝ} (hη : 0 < η) :
    ∃ F : Finset S.Index, ∃ xF : K.kerᗮ,
      (∀ j ∉ F, S.rightBasis.repr xF j = 0) ∧
      ‖(K.kerOrthogonalEquivRange.symm g : H₁) - (xF : H₁)‖ ≤ η ∧
      ‖(g : H₂) - K (xF : H₁)‖ ≤ η := by
  let horth := S.rightBasis.orthonormal
  rcases exists_rangeInverse_finset_sum S g hη with
    ⟨F, happrox, hdata⟩
  let coeff : S.Index → ℝ := fun j ↦
    inner ℝ (S.leftBasis j : H₂) (g : H₂) / S.singularValue j
  let xF : K.kerᗮ :=
    Finset.sum F fun j ↦ coeff j • (S.rightBasis j : K.kerᗮ)
  have hxF :
      ((xF : K.kerᗮ) : H₁) =
        Finset.sum F fun j ↦ coeff j • (S.rightBasis j : H₁) := by
    -- Forgetting the subtype turns the finite `K.kerᗮ` head into the ambient finite singular head.
    simp [xF, coeff]
  refine ⟨F, xF, ?_, ?_, ?_⟩
  · intro j hj
    -- Coordinates outside the chosen finite head vanish because only basis vectors from `F` appear.
    rw [HilbertBasis.repr_apply_apply, inner_sum]
    refine Finset.sum_eq_zero ?_
    intro k hk
    have hkj : j ≠ k := by
      intro hkj
      apply hj
      simpa [hkj] using hk
    rw [inner_smul_right]
    simp [horth.inner_eq_zero hkj]
  · -- Rewrite the ambient approximation statement through the subtype-packaged finite head.
    simpa [hxF.symm, coeff] using happrox
  · -- The mapped finite head is the same ambient sum viewed through `K`.
    simpa [hxF.symm, coeff] using hdata

/-- Under `S.length = ⊤`, the canonical `N`-mode head of the range
pseudoinverse is the finite right-basis sum over the first `N` `natIndex` modes. -/
def truncatedRangeInverse
    (S : SingularSystem K) (g : K.range)
    (h_length : S.length = ⊤) (N : ℕ) : K.kerᗮ :=
  Finset.sum ((Finset.range N).image (S.natIndex h_length)) fun j ↦
    ((inner ℝ (S.leftBasis j : H₂) (g : H₂) / S.singularValue j) •
      (S.rightBasis j : K.kerᗮ))

/-- The canonical `N`-mode range-pseudoinverse head has no right-basis
coordinates outside the first `N` `natIndex` modes. -/
theorem truncatedRangeInverse_support
    (S : SingularSystem K) (g : K.range)
  (h_length : S.length = ⊤) (N : ℕ) :
    ∀ j ∉ (Finset.range N).image (S.natIndex h_length),
      S.rightBasis.repr (S.truncatedRangeInverse g h_length N) j = 0 := by
  intro j hj
  -- Read the Hilbert-basis coefficient of the finite head and use orthogonality off its support.
  dsimp [truncatedRangeInverse]
  rw [HilbertBasis.repr_apply_apply, inner_sum]
  refine Finset.sum_eq_zero ?_
  intro k hk
  have hkj : j ≠ k := by
    intro hkj
    apply hj
    simpa [hkj] using hk
  rw [inner_smul_right]
  simp [S.rightBasis.orthonormal.inner_eq_zero hkj]

/-- Once the canonical `natIndex` initial segments are far enough out,
every later head approximates both the range pseudoinverse and the original exact datum with the
same prescribed tolerance. -/
theorem eventually_truncatedRangeInverse_approx
    (S : SingularSystem K) (g : K.range)
    (h_length : S.length = ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ N0 : ℕ,
      ∀ N ≥ N0,
        ‖(K.kerOrthogonalEquivRange.symm g : H₁) -
            (S.truncatedRangeInverse g h_length N : H₁)‖ ≤ η ∧
          ‖(g : H₂) - K (S.truncatedRangeInverse g h_length N : H₁)‖ ≤ η := by
  let F : ℕ → Finset S.Index := fun N ↦ (Finset.range N).image (S.natIndex h_length)
  let f : S.Index → H₁ := fun j ↦
    ((inner ℝ (S.leftBasis j : H₂) (g : H₂) / S.singularValue j) •
      (S.rightBasis j : H₁))
  let pinv : H₁ := (K.kerOrthogonalEquivRange.symm g : H₁)
  have hFmono : Monotone F := by
    intro m n hmn j hj
    rcases Finset.mem_image.1 hj with ⟨i, hi, rfl⟩
    refine Finset.mem_image.2 ?_
    exact ⟨i, Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hi) hmn), rfl⟩
  have hFcover : ∀ j : S.Index, ∃ N, j ∈ F N := by
    intro j
    have hj_lt : (j : ℕ∞) < ⊤ := by
      simpa [h_length] using j.2
    have hj_eq : S.natIndex h_length ((j : ℕ∞).toNat) = j := by
      apply Subtype.ext
      simp [ENat.natCast_toNat (ne_of_lt hj_lt)]
    refine ⟨(j : ℕ∞).toNat + 1, Finset.mem_image.2 ?_⟩
    exact ⟨(j : ℕ∞).toNat, Finset.mem_range.2 (Nat.lt_succ_self _), hj_eq⟩
  have hFtendsto : Tendsto F atTop atTop := by
    -- The canonical initial-segment supports are cofinal among finite singular heads.
    exact hFmono.tendsto_atTop_finset hFcover
  have hsum : HasSum f pinv := by
    -- Expand the range pseudoinverse in the right-basis coefficient series.
    simpa [f, pinv] using hasSum_rangeInverse S g
  have hsumH₁ :
      Tendsto (fun N ↦ Finset.sum (F N) fun j ↦ f j) atTop (𝓝 pinv) := by
    -- Compose the full series convergence with the cofinal canonical-head family.
    exact hsum.comp hFtendsto
  have hmap : K pinv = (g : H₂) := by
    -- Applying `K` to the range pseudoinverse recovers the exact datum.
    simpa only [K.kerOrthogonalRangeRestrict_apply, pinv] using
      congrArg (fun y : K.range ↦ (y : H₂)) (K.kerOrthogonalEquivRange_symm_apply g)
  have hsumMap :
      HasSum (fun j : S.Index ↦ K (f j)) (g : H₂) := by
    -- Mapping the same series through `K` gives the exact-datum expansion.
    simpa [f, hmap] using hsum.mapL K
  have hsumH₂ :
      Tendsto (fun N ↦ Finset.sum (F N) fun j ↦ K (f j)) atTop (𝓝 (g : H₂)) := by
    -- The mapped canonical heads therefore converge to `g`.
    exact hsumMap.comp hFtendsto
  have hH₁ :
      ∀ᶠ N : ℕ in atTop,
        ‖pinv - Finset.sum (F N) (fun j ↦ f j)‖ < η := by
    -- Eventually every canonical head is `η`-close to the range pseudoinverse.
    filter_upwards [hsumH₁.eventually (Metric.ball_mem_nhds pinv hη)] with N hN
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hN
  have hH₂ :
      ∀ᶠ N : ℕ in atTop,
        ‖(g : H₂) - Finset.sum (F N) (fun j ↦ K (f j))‖ < η := by
    -- The same heads map to `η`-close approximations of the exact datum.
    filter_upwards [hsumH₂.eventually (Metric.ball_mem_nhds (g : H₂) hη)] with N hN
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hN
  rcases Filter.mem_atTop_sets.1 (hH₁.and hH₂) with ⟨N0, hN0⟩
  refine ⟨N0, ?_⟩
  intro N hNN0
  have hN := hN0 N hNN0
  rcases hN with ⟨hN₁, hN₂⟩
  constructor
  · -- Rewrite the ambient `H₁` partial sum as the canonical subtype-valued head.
    have hhead :
        ((S.truncatedRangeInverse g h_length N : K.kerᗮ) : H₁) =
          Finset.sum (F N) (fun j ↦ f j) := by
      simp [truncatedRangeInverse, F, f]
    simpa [hhead] using hN₁.le
  · -- Rewrite the mapped partial sum through the same canonical head.
    have hheadMap :
        K (S.truncatedRangeInverse g h_length N : H₁) =
          Finset.sum (F N) (fun j ↦ K (f j)) := by
      simp [truncatedRangeInverse, F, f, map_sum]
    simpa [hheadMap] using hN₂.le

/-- The canonical `natIndex` initial segments approximate both the range
pseudoinverse and the original exact datum. -/
theorem exists_truncatedRangeInverse_approx
    (S : SingularSystem K) (g : K.range)
    (h_length : S.length = ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ,
      ‖(K.kerOrthogonalEquivRange.symm g : H₁) -
          (S.truncatedRangeInverse g h_length N : H₁)‖ ≤ η ∧
      ‖(g : H₂) - K (S.truncatedRangeInverse g h_length N : H₁)‖ ≤ η := by
  obtain ⟨N, hN⟩ := S.eventually_truncatedRangeInverse_approx g h_length hη
  exact ⟨N, hN N le_rfl⟩

/-- The canonical `N`-mode range-pseudoinverse head is the finite
right-basis truncation of the full range pseudoinverse. -/
theorem truncatedRangeInverse_eq_sum_repr
    (S : SingularSystem K) (g : K.range)
    (h_length : S.length = ⊤) (N : ℕ) :
    S.truncatedRangeInverse g h_length N =
      Finset.sum ((Finset.range N).image (S.natIndex h_length)) fun j ↦
        (S.rightBasis.repr (K.kerOrthogonalEquivRange.symm g) j) •
          (S.rightBasis j : K.kerᗮ) := by
  -- Rewrite the explicit coefficient formula through the right-basis coordinates of the
  -- range pseudoinverse.
  rw [truncatedRangeInverse]
  refine Finset.sum_congr rfl ?_
  intro j hj
  exact congrArg (fun c : ℝ ↦ c • S.rightBasis j) (S.rangeInverse_repr g j).symm

/-- Every canonical initial segment is norm-controlled by the full
range pseudoinverse. -/
theorem norm_truncatedRangeInverse_le
    (S : SingularSystem K) (g : K.range)
    (h_length : S.length = ⊤) (N : ℕ) :
    ‖(S.truncatedRangeInverse g h_length N : H₁)‖ ≤
      ‖(K.kerOrthogonalEquivRange.symm g : H₁)‖ := by
  rw [S.truncatedRangeInverse_eq_sum_repr g h_length N]
  exact S.rightBasis.norm_sum_repr_smul_le _ (K.kerOrthogonalEquivRange.symm g)

/-- On its supported singular modes, the canonical `N`-mode head has
the same right-basis coordinates as the full range pseudoinverse. -/
theorem truncatedRangeInverse_repr_of_mem
    (S : SingularSystem K) (g : K.range)
    (h_length : S.length = ⊤) {N : ℕ} {j : S.Index}
    (hj :
      j ∈ (Finset.range N).image (S.natIndex h_length)) :
    S.rightBasis.repr (S.truncatedRangeInverse g h_length N) j =
      S.rightBasis.repr (K.kerOrthogonalEquivRange.symm g) j := by
  have hnorm : ‖(S.rightBasis j : K.kerᗮ)‖ = 1 := by
    -- Every right-basis vector has norm `1`.
    simpa using S.rightBasis.orthonormal.norm_eq_one j
  -- Rewrite the canonical head as the finite right-basis truncation of the full pseudoinverse.
  rw [S.truncatedRangeInverse_eq_sum_repr g h_length N]
  rw [HilbertBasis.repr_apply_apply, inner_sum]
  rw [Finset.sum_eq_single_of_mem j hj]
  · -- On the supported coordinate `j`, only the diagonal basis term survives.
    rw [inner_smul_right]
    simp [hnorm]
  · intro k hk hkj
    -- Off the diagonal, orthonormality kills every other summand in the finite head.
    rw [inner_smul_right]
    simp [S.rightBasis.orthonormal.inner_eq_zero hkj.symm]

/-- Later canonical heads move by at most the current tail of the full
range pseudoinverse. -/
theorem norm_truncatedRangeInverse_sub_le
    (S : SingularSystem K) (g : K.range)
    (h_length : S.length = ⊤) {NCore NStage : ℕ}
    (hN : NCore ≤ NStage) :
    ‖(S.truncatedRangeInverse g h_length NStage : H₁) -
        (S.truncatedRangeInverse g h_length NCore : H₁)‖ ≤
      ‖(K.kerOrthogonalEquivRange.symm g : H₁) -
          (S.truncatedRangeInverse g h_length NCore : H₁)‖ := by
  let FCore : Finset S.Index := (Finset.range NCore).image (S.natIndex h_length)
  let FStage : Finset S.Index := (Finset.range NStage).image (S.natIndex h_length)
  let xCore : K.kerᗮ := S.truncatedRangeInverse g h_length NCore
  let xStage : K.kerᗮ := S.truncatedRangeInverse g h_length NStage
  have hproj :
      xStage - xCore =
        Finset.sum FStage fun j ↦
          (S.rightBasis.repr ((K.kerOrthogonalEquivRange.symm g) - xCore) j) •
            (S.rightBasis j : K.kerᗮ) := by
    -- Compare the stage difference with the projected tail on each right-basis coordinate.
    apply S.rightBasis.repr.injective
    ext j
    have hnormj : ‖(S.rightBasis j : K.kerᗮ)‖ = 1 := by
      -- Every right-basis vector again has unit norm on the coordinate being tested.
      simpa using S.rightBasis.orthonormal.norm_eq_one j
    have hreprStage :
        S.rightBasis.repr (xStage - xCore) j =
          S.rightBasis.repr xStage j - S.rightBasis.repr xCore j := by
      -- Read the stage difference through the linearity of the right-basis coordinates.
      simpa using
        congrArg (fun u : lp (fun _ : S.Index ↦ ℝ) 2 => u j)
          (map_sub (S.rightBasis.repr) xStage xCore)
    have hreprTail :
        S.rightBasis.repr ((K.kerOrthogonalEquivRange.symm g) - xCore) j =
          S.rightBasis.repr (K.kerOrthogonalEquivRange.symm g) j -
            S.rightBasis.repr xCore j := by
      -- The same coordinate linearity identifies the tail coefficients.
      simpa using
        congrArg (fun u : lp (fun _ : S.Index ↦ ℝ) 2 => u j)
          (map_sub (S.rightBasis.repr) (K.kerOrthogonalEquivRange.symm g) xCore)
    by_cases hjStage : j ∈ FStage
    · have hsum :
          S.rightBasis.repr
              (Finset.sum FStage fun k ↦
                (S.rightBasis.repr ((K.kerOrthogonalEquivRange.symm g) - xCore) k) •
                  (S.rightBasis k : K.kerᗮ)) j =
            S.rightBasis.repr ((K.kerOrthogonalEquivRange.symm g) - xCore) j := by
        rw [HilbertBasis.repr_apply_apply, inner_sum, Finset.sum_eq_single_of_mem j hjStage]
        · -- On the stage support, the projection keeps exactly the `j`-th tail coordinate.
          rw [inner_smul_right]
          simp [hnormj]
        · intro k hk hkj
          -- Off the diagonal, orthonormality kills the other basis coordinates.
          rw [inner_smul_right]
          simp [S.rightBasis.orthonormal.inner_eq_zero hkj.symm]
      have hstage :
          S.rightBasis.repr xStage j =
            S.rightBasis.repr (K.kerOrthogonalEquivRange.symm g) j := by
        simpa [xStage, FStage] using
          S.truncatedRangeInverse_repr_of_mem g h_length (N := NStage) hjStage
      -- On the larger support, the stage head matches the pseudoinverse coordinate exactly.
      rw [hreprStage, hsum, hreprTail, hstage]
    · have hsum :
          S.rightBasis.repr
              (Finset.sum FStage fun k ↦
                (S.rightBasis.repr ((K.kerOrthogonalEquivRange.symm g) - xCore) k) •
                  (S.rightBasis k : K.kerᗮ)) j =
            0 := by
        rw [HilbertBasis.repr_apply_apply, inner_sum]
        refine Finset.sum_eq_zero ?_
        intro k hk
        have hkj : j ≠ k := by
          intro hkj
          apply hjStage
          simpa [hkj] using hk
        -- Outside the chosen stage support, every basis summand is orthogonal to `j`.
        rw [inner_smul_right]
        simp [S.rightBasis.orthonormal.inner_eq_zero hkj]
      have hjCore : j ∉ FCore := by
        intro hjCore
        apply hjStage
        rcases Finset.mem_image.1 hjCore with ⟨i, hi, rfl⟩
        refine Finset.mem_image.2 ?_
        exact ⟨i, Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hi) hN), rfl⟩
      have hstage :
          S.rightBasis.repr xStage j = 0 := by
        simpa [xStage, FStage] using
          S.truncatedRangeInverse_support g h_length NStage j hjStage
      have hcore :
          S.rightBasis.repr xCore j = 0 := by
        simpa [xCore, FCore] using
          S.truncatedRangeInverse_support g h_length NCore j hjCore
      -- Outside the larger support, both canonical heads and the projected tail vanish.
      rw [hreprStage, hstage, hcore]
      simpa [hreprTail] using hsum.symm
  have hnorm :
      ‖xStage - xCore‖ ≤ ‖(K.kerOrthogonalEquivRange.symm g) - xCore‖ := by
    -- The stage difference is a finite right-basis projection of the remaining tail.
    rw [hproj]
    exact
      S.rightBasis.norm_sum_repr_smul_le
        FStage
        ((K.kerOrthogonalEquivRange.symm g) - xCore)
  -- Forget the subtype notation and rewrite both norms in the ambient Hilbert space.
  simpa [xStage, xCore, norm_sub_rev] using hnorm

end ContinuousLinearMap.SingularSystem
