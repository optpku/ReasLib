/-
Copyright (c) 2023 Chenyi Li, Ziyu Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Penghao Yu, Zhipeng Cao, Shengyang Xu, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # First-order characterizations of convexity

Linear support is an algebraic condition. Derivative versions use affine paths
and the scalar convex derivative API, without completeness or dimension assumptions.
-/

public section

open Set

/-- A real function differentiable on an open convex set is convex there if its derivative is
nondecreasing on that set. -/
theorem MonotoneOn.convexOn_of_deriv_of_isOpen (I : Set ℝ) (φ : ℝ → ℝ)
    (hI_convex : Convex ℝ I) (hI_open : IsOpen I) (hφ_diff : DifferentiableOn ℝ φ I)
    (hφ'_mono : MonotoneOn (deriv φ) I) :
    ConvexOn ℝ I φ := by
  have hφ_diff_interior : DifferentiableOn ℝ φ (interior I) := by
    simpa [hI_open.interior_eq] using hφ_diff
  have hφ'_mono_interior : MonotoneOn (deriv φ) (interior I) := by
    simpa [hI_open.interior_eq] using hφ'_mono
  exact MonotoneOn.convexOn_of_deriv hI_convex hφ_diff.continuousOn hφ_diff_interior
    hφ'_mono_interior

/-- A real function differentiable on an open convex set is strictly convex there if its
derivative is strictly increasing on that set. -/
theorem StrictMonoOn.strictConvexOn_of_deriv_of_isOpen (I : Set ℝ) (φ : ℝ → ℝ)
    (hI_convex : Convex ℝ I) (hI_open : IsOpen I) (hφ_diff : DifferentiableOn ℝ φ I)
    (hφ'_strictMono : StrictMonoOn (deriv φ) I) :
    StrictConvexOn ℝ I φ := by
  have hφ'_strictMono_interior : StrictMonoOn (deriv φ) (interior I) := by
    simpa [hI_open.interior_eq] using hφ'_strictMono
  exact StrictMonoOn.strictConvexOn_of_deriv hI_convex hφ_diff.continuousOn
    hφ'_strictMono_interior

/-- A linear support at each point of a convex set implies convexity. -/
theorem convexOn_of_forall_linear_support {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} {g : E → Module.Dual ℝ E} {s : Set E} (hs : Convex ℝ s)
    (h : ∀ x ∈ s, ∀ y ∈ s, f x + g x (y - x) ≤ f y) : ConvexOn ℝ s f := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  have hz : z ∈ s := hs hx hy ha hb hab
  have hzx := h z hz x hx
  have hzy := h z hz y hy
  have hv : a • (x - z) + b • (y - z) = 0 := by
    calc
      _ = (a • x + b • y) - (a + b) • z := by
        simp only [smul_sub, add_smul]; abel
      _ = 0 := by rw [hab, one_smul]; exact sub_self z
  have hg : a * g z (x - z) + b * g z (y - z) = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, hv, map_zero]
  have hx' := mul_le_mul_of_nonneg_left hzx ha
  have hy' := mul_le_mul_of_nonneg_left hzy hb
  change f z ≤ a * f x + b * f y
  have hsum : (a + b) * f z = f z := by rw [hab, one_mul]
  nlinarith [add_le_add hx' hy']

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {s : Set E}

/-- The derivative at one point of a convex function is a global support on its set. -/
theorem ConvexOn.firstOrder_of_hasFDerivAt {x y : E} {f' : E →L[ℝ] ℝ}
    (hf : ConvexOn ℝ s f) (hfx : HasFDerivAt f f' x) (hx : x ∈ s) (hy : y ∈ s) :
    f x + f' (y - x) ≤ f y := by
  let l : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have hl : HasDerivAt l (y - x) (0 : ℝ) := AffineMap.hasDerivAt_lineMap
  have h0 : HasFDerivAt f f' (l 0) := by simpa [l] using hfx
  have hg := h0.comp_hasDerivAt 0 hl
  have hle := (hf.comp_affineMap l).le_slope_of_hasDerivAt
    (by simpa [l] using hx) (by simpa [l] using hy) (by norm_num : (0 : ℝ) < 1) hg
  dsimp [l] at hle
  simp only [slope_def_field, sub_zero, div_one, Function.comp_apply,
    AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at hle
  linarith

/-- For a convex function differentiable at a feasible point `x`, the decrease to
any feasible point `y` is bounded by the distance times the derivative norm at `x`. -/
theorem ConvexOn.sub_le_dist_mul_norm_fderiv {x y : E}
    (hf : ConvexOn ℝ s f) (hfx : DifferentiableAt ℝ f x) (hx : x ∈ s) (hy : y ∈ s) :
    f x - f y ≤ dist x y * ‖fderiv ℝ f x‖ := by
  have hsupport := hf.firstOrder_of_hasFDerivAt hfx.hasFDerivAt hx hy
  have hneg : fderiv ℝ f x (y - x) = -fderiv ℝ f x (x - y) := by
    rw [← neg_sub x y, map_neg]
  rw [hneg] at hsupport
  calc
    f x - f y ≤ fderiv ℝ f x (x - y) := by linarith
    _ ≤ ‖fderiv ℝ f x (x - y)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖fderiv ℝ f x‖ * ‖x - y‖ := (fderiv ℝ f x).le_opNorm _
    _ = dist x y * ‖fderiv ℝ f x‖ := by rw [dist_eq_norm, mul_comm]

/-- If a convex function is constant with value `v` on a nonempty subset `t` of its
domain, its gap above `v` at a differentiable feasible point `x` is bounded by the
distance to `t` times the derivative norm at `x`. -/
theorem ConvexOn.sub_le_infDist_mul_norm_fderiv {x : E} {t : Set E} {v : ℝ}
    (hf : ConvexOn ℝ s f) (hfx : DifferentiableAt ℝ f x) (hx : x ∈ s)
    (hts : t ⊆ s) (ht : t.Nonempty) (hv : ∀ y ∈ t, f y = v) :
    f x - v ≤ Metric.infDist x t * ‖fderiv ℝ f x‖ := by
  have hpoint (y : E) (hy : y ∈ t) : f x - v ≤ dist x y * ‖fderiv ℝ f x‖ := by
    rw [← hv y hy]
    exact hf.sub_le_dist_mul_norm_fderiv hfx hx (hts hy)
  by_cases hzero : ‖fderiv ℝ f x‖ = 0
  · obtain ⟨y, hy⟩ := ht
    simpa [hzero] using hpoint y hy
  · have hpos : 0 < ‖fderiv ℝ f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    apply (div_le_iff₀ hpos).mp
    exact (Metric.le_infDist ht).mpr fun y hy ↦ (div_le_iff₀ hpos).mpr (hpoint y hy)

/-- For a convex function, a Fréchet derivative within its domain at a feasible point
gives an affine lower support at every point of the domain. -/
theorem ConvexOn.firstOrder_of_hasFDerivWithinAt {x y : E} {f' : E →L[ℝ] ℝ}
    (hf : ConvexOn ℝ s f) (hfx : HasFDerivWithinAt f f' s x) (hx : x ∈ s) (hy : y ∈ s) :
    f x + f' (y - x) ≤ f y := by
  let l : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have hmaps : MapsTo l (Icc (0 : ℝ) 1) s := hf.1.mapsTo_lineMap hx hy
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ l) :=
    (hf.comp_affineMap l).subset hmaps (convex_Icc 0 1)
  have hd : HasDerivWithinAt (f ∘ l) (f' (y - x)) (Icc (0 : ℝ) 1) 0 :=
    hfx.comp_hasDerivWithinAt_of_eq (0 : ℝ) AffineMap.hasDerivWithinAt_lineMap hmaps
      (AffineMap.lineMap_apply_zero x y).symm
  have hle := hconv.le_slope_of_hasDerivWithinAt (by simp)
    (show (1 : ℝ) ∈ Icc 0 1 by simp) zero_lt_one hd
  simp only [l, slope_def_field, sub_zero, div_one, Function.comp_apply,
    AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at hle
  linarith

/-- Convexity is equivalent to the derivative support inequalities. -/
theorem convexOn_iff_forall_fderiv_support {f' : E → E →L[ℝ] ℝ}
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f x + f' x (y - x) ≤ f y := by
  refine ⟨fun h x hx y hy ↦ h.firstOrder_of_hasFDerivAt (hf x hx) hx hy, ?_⟩
  exact convexOn_of_forall_linear_support (g := fun x ↦ (f' x).toLinearMap) hs

private lemma lineMap_mem {x y : E} (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : AffineMap.lineMap x y t ∈ s := by
  simpa [AffineMap.lineMap_apply_module', add_comm] using hs.add_smul_sub_mem hx hy ht

private lemma hasDerivAt_comp_lineMap {f' : E → E →L[ℝ] ℝ} {x y : E}
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x)
    (hx : x ∈ s) (hy : y ∈ s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (f ∘ AffineMap.lineMap x y) (f' (AffineMap.lineMap x y t) (y - x)) t :=
  (hf _ (lineMap_mem hs hx hy ht)).comp_hasDerivAt t AffineMap.hasDerivAt_lineMap

/-- Convexity is equivalent to nonnegative derivative difference pairings. -/
theorem convexOn_iff_monotone_fderiv {f' : E → E →L[ℝ] ℝ}
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, 0 ≤ (f' x - f' y) (x - y) := by
  constructor
  · intro h x hx y hy
    have hxy := h.firstOrder_of_hasFDerivAt (hf x hx) hx hy
    have hyx := h.firstOrder_of_hasFDerivAt (hf y hy) hy hx
    have hneg : f' x (y - x) = - f' x (x - y) := by rw [← neg_sub x y, map_neg]
    change 0 ≤ f' x (x - y) - f' y (x - y)
    linarith
  · intro hmono
    apply (convexOn_iff_forall_fderiv_support hs hf).mpr
    intro x hx y hy
    let l : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
    have hd := fun t ht ↦ hasDerivAt_comp_lineMap hs hf hx hy (t := t) ht
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (f ∘ l) (fun t ↦ f' (l t) (y - x)) (by norm_num : (0 : ℝ) < 1)
      (HasDerivAt.continuousOn hd) (fun t ht ↦ hd t (Ioo_subset_Icc_self ht))
    have hm := hmono (l c) (lineMap_mem hs hx hy (Ioo_subset_Icc_self hc)) x hx
    have hm' : 0 ≤ c * ((f' (l c) - f' x) (y - x)) := by
      simpa [l, AffineMap.lineMap_apply_module', map_smul] using hm
    have hp := nonneg_of_mul_nonneg_right hm' hc.1
    change 0 ≤ f' (l c) (y - x) - f' x (y - x) at hp
    simp only [l, Function.comp_apply, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one, sub_zero, div_one] at he
    change f' (l c) (y - x) = f y - f x at he
    linarith

private lemma lineMap_sub_lineMap (x y : E) (t u : ℝ) :
    AffineMap.lineMap x y t - AffineMap.lineMap x y u = (t - u) • (y - x) := by
  simp only [AffineMap.lineMap_apply_module', sub_smul]
  abel

private lemma strictConvexOn_comp_lineMap {x y : E} (hf : StrictConvexOn ℝ s f)
    (hne : x ≠ y) :
    StrictConvexOn ℝ ((AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E) ⁻¹' s)
      (f ∘ AffineMap.lineMap x y) := by
  refine ⟨(hf.convexOn.comp_affineMap (AffineMap.lineMap x y)).1, ?_⟩
  intro t ht u hu htu a b ha hb hab
  change f (AffineMap.lineMap x y (a • t + b • u)) < _
  rw [Convex.combo_affine_apply hab]
  exact hf.2 ht hu (fun he ↦ htu (AffineMap.lineMap_injective ℝ hne he)) ha hb hab

/-- Strict convexity is equivalent to positive derivative difference pairings at distinct points. -/
theorem strictConvexOn_iff_strictMono_fderiv {f' : E → E →L[ℝ] ℝ}
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x) :
    StrictConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < (f' x - f' y) (x - y) := by
  constructor
  · intro h x hx y hy hne
    let l : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
    have hd (t : ℝ) (ht : l t ∈ s) :
        HasDerivAt (f ∘ l) (f' (l t) (y - x)) t :=
      (hf _ ht).comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
    have hm := (strictConvexOn_comp_lineMap h hne).strictMonoOn_deriv
      (fun t ht ↦ (hd t ht).differentiableAt)
      (show (0 : ℝ) ∈ l ⁻¹' s by simpa [l] using hx)
      (show (1 : ℝ) ∈ l ⁻¹' s by simpa [l] using hy) (by norm_num : (0 : ℝ) < 1)
    rw [(hd 0 (by simpa [l] using hx)).deriv,
      (hd 1 (by simpa [l] using hy)).deriv] at hm
    simp only [l, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at hm
    have hneg : f' x (x - y) = - f' x (y - x) := by rw [← neg_sub y x, map_neg]
    have hneg' : f' y (x - y) = - f' y (y - x) := by rw [← neg_sub y x, map_neg]
    change 0 < f' x (x - y) - f' y (x - y)
    linarith
  · intro hmono
    refine ⟨hs, ?_⟩
    intro x hx y hy hne a b ha hb hab
    let l : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
    let g : ℝ → ℝ := f ∘ l
    have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt g (f' (l t) (y - x)) t := hasDerivAt_comp_lineMap hs hf hx hy ht
    have hdm : StrictMonoOn (deriv g) (interior (Icc (0 : ℝ) 1)) := by
      intro t ht u hu htu
      have ht' := interior_subset ht
      have hu' := interior_subset hu
      have hne' : l u ≠ l t := fun he ↦ (ne_of_gt htu) (AffineMap.lineMap_injective ℝ hne he)
      have hm := hmono (l u) (lineMap_mem hs hx hy hu')
        (l t) (lineMap_mem hs hx hy ht') hne'
      have hm' : 0 < (u - t) * ((f' (l u) - f' (l t)) (y - x)) := by
        simpa only [l, lineMap_sub_lineMap, map_smul, smul_eq_mul] using hm
      have hp := pos_of_mul_pos_right hm' (sub_pos.mpr htu).le
      rw [(hd t ht').deriv, (hd u hu').deriv]
      change 0 < f' (l u) (y - x) - f' (l t) (y - x) at hp
      linarith
    have hg := hdm.strictConvexOn_of_deriv (convex_Icc (0 : ℝ) 1)
      (HasDerivAt.continuousOn hd)
    have hc := hg.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) (by norm_num : (0 : ℝ) ≠ 1) ha hb hab
    have hl : l (a • (0 : ℝ) + b • (1 : ℝ)) = a • x + b • y := by
      rw [Convex.combo_affine_apply hab]
      simp [l]
    simpa only [g, Function.comp_apply, hl, l,
      AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using hc

end Normed


section SegmentRestriction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Restricting a strictly convex function to the affine segment between distinct domain points preserves strict convexity on the unit interval. -/
lemma strictConvexOnSegmentLineMap
    (ω : E → ℝ) (D : Set E) (hω : StrictConvexOn ℝ D ω) {x y : E}
    (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ ω (AffineMap.lineMap y x t)) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro s hs t ht hst a b ha hb hab
  -- Put the segment endpoints back in `D` using convexity of the original domain.
  have hsD : AffineMap.lineMap y x s ∈ D := hω.1.lineMap_mem hy hx hs
  have htD : AffineMap.lineMap y x t ∈ D := hω.1.lineMap_mem hy hx ht
  have hline_injective :
      Function.Injective (AffineMap.lineMap y x : ℝ → E) :=
    AffineMap.lineMap_injective (k := ℝ) (p₀ := y) (p₁ := x) hxy.symm
  have hst' : AffineMap.lineMap y x s ≠ AffineMap.lineMap y x t := by
    intro hst_line
    exact hst (hline_injective hst_line)
  -- Transport strict convexity through the affine combination formula for `lineMap`.
  have hstrict := hω.2 hsD htD hst' ha hb hab
  -- Normalize the affine combination on the parameter line before applying `ω`.
  calc
    (fun t : ℝ ↦ ω ((AffineMap.lineMap y x) t)) (a • s + b • t)
        = ω ((AffineMap.lineMap y x) (a • s + b • t)) := rfl
    _ = ω (a • (AffineMap.lineMap y x) s + b • (AffineMap.lineMap y x) t) := by
          rw [Convex.combo_affine_apply hab]
    _ < a • (fun t : ℝ ↦ ω ((AffineMap.lineMap y x) t)) s
          + b • (fun t : ℝ ↦ ω ((AffineMap.lineMap y x) t)) t := hstrict


end SegmentRestriction

/-- Evaluating a real linear functional on the displacement from a fixed point
gives a convex function on every convex domain. -/
theorem LinearMap.convexOn_comp_sub_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Q : Set E} (hQ_convex : Convex ℝ Q) (s : E →ₗ[ℝ] ℝ) (x₀ : E) :
    ConvexOn ℝ Q (fun x => s (x - x₀)) := by
  have h := (s.convexOn hQ_convex).add_const (-s x₀)
  change ConvexOn ℝ Q (fun x => s x + -s x₀) at h
  simpa only [map_sub, sub_eq_add_neg, map_add, map_neg] using h
