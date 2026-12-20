/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
public import ReasLib.Analysis.Convex.Conjugate.Restricted
import ReasLib.Analysis.Convex.Conjugate.Primal
import ReasLib.Analysis.Convex.SubdifferentialBounded

/-!
# A local gradient formula for restricted conjugates

Suppose the gradient of a real function agrees locally with an open partial
homeomorphism. If the conjugate restricted to a set is represented near the
dual point by the finite pairing difference at the inverse image, then its
real part is differentiable there and its gradient is the inverse map. The
argument uses local supporting affine functions of the conjugate.
-/

public section

noncomputable section

open Filter Set Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma restricted_eq_primal (C : Set E) (φ : E → ℝ) :
    conjugateFunctional C φ =
      conjugate_function_primal (fun x ↦ @ite EReal (x ∈ C) (Classical.propDecidable _) (φ x : EReal) ⊤) := by
  classical
  rw [primalConjugate_eq_iSup]
  funext y
  rw [conjugateFunctional_def]
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨x, hx, rfl⟩
    refine le_iSup_of_le x ?_
    simp [hx, toDualMap_apply_apply, EReal.coe_sub]
  · apply iSup_le
    intro x
    by_cases hx : x ∈ C
    · simpa [hx, toDualMap_apply_apply, EReal.coe_sub] using
        (le_sSup (s := (fun z : E ↦ ((inner ℝ z y - φ z : ℝ) : EReal)) '' C)
          (mem_image_of_mem _ hx))
    · simp [hx]

private def ray (a v : E) (t : ℝ) : E := (1 + t)⁻¹ • (a + t • v)

private def perspective (φ : E → ℝ) (a v : E) (t : ℝ) : ℝ :=
  (1 + t) * φ (ray a v t)

private lemma hasDerivAt_ray (a v : E) {t : ℝ} (ht : 1 + t ≠ 0) :
    HasDerivAt (ray a v) ((1 + t)⁻¹ • (v - ray a v t)) t := by
  have h₁ := ((hasDerivAt_id t).const_add 1).inv ht
  have h₂ := ((hasDerivAt_id t).smul_const v).const_add a
  have hd := h₁.smul h₂
  change HasDerivAt (ray a v) _ t at hd
  convert hd using 1
  simp only [ray, one_smul, smul_sub, smul_smul, div_eq_mul_inv, pow_two, mul_inv_rev, Pi.inv_apply, id_eq]
  module

variable [FiniteDimensional ℝ E]

private lemma hasDerivAt_perspective (φ : E → ℝ) (a v : E) {t : ℝ}
    (ht : 1 + t ≠ 0) {p : E} (hp : HasGradientAt φ p (ray a v t)) :
    HasDerivAt (perspective φ a v)
      (φ (ray a v t) + ⟪p, v - ray a v t⟫_ℝ) t := by
  have hd := hp.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ray a v ht)
  have he := ((hasDerivAt_id t).const_add 1).mul hd
  change HasDerivAt (perspective φ a v) _ t at he
  convert he using 1
  simp [toDual_apply_apply, ht]

private lemma hasDerivAt_perspective_vel (φ : E → ℝ) (a v w : E) {t : ℝ}
    (ht : 1 + t ≠ 0) {p : E} (hp : HasGradientAt φ p (ray a v t)) :
    HasDerivAt (fun r : ℝ ↦ perspective φ a (v + r • w) t) (t * ⟪p, w⟫_ℝ) 0 := by
  have hd : HasDerivAt (fun r : ℝ ↦ ray a (v + r • w) t)
      ((1 + t)⁻¹ • (t • w)) 0 := by
    have hd₁ := ((((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v).const_smul t).const_add a
    have hd₂ := hd₁.const_smul (1 + t)⁻¹
    simp only [one_smul] at hd₂
    convert hd₂ using 1
    funext r
    rfl
  have he := hp.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
  have hf := he.const_mul (1 + t)
  change HasDerivAt (fun r : ℝ ↦ perspective φ a (v + r • w) t) _ 0 at hf
  convert hf using 1
  simp [toDual_apply_apply, ← mul_assoc, ht]

private lemma hasDerivAt_perspective_start (φ : E → ℝ) (a v w : E) {t : ℝ}
    (ht : 1 + t ≠ 0) {p : E} (hp : HasGradientAt φ p (ray a v t)) :
    HasDerivAt (fun r : ℝ ↦ perspective φ (a + r • w) v t) ⟪p, w⟫_ℝ 0 := by
  have hd : HasDerivAt (fun r : ℝ ↦ ray (a + r • w) v t)
      ((1 + t)⁻¹ • w) 0 := by
    have hd₁ := (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add a).add_const (t • v)
    have hd₂ := hd₁.const_smul (1 + t)⁻¹
    simp only [one_smul] at hd₂
    convert hd₂ using 1
    funext r
    rfl
  have he := hp.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
  have hf := he.const_mul (1 + t)
  change HasDerivAt (fun r : ℝ ↦ perspective φ (a + r • w) v t) _ 0 at hf
  convert hf using 1
  simp [toDual_apply_apply, ht]

private lemma deriv_nonpos_of_right_max {f : ℝ → ℝ} {r d : ℝ}
    (hd : HasDerivAt f d r) (hm : ∀ᶠ s in 𝓝[>] r, f s ≤ f r) : d ≤ 0 := by
  apply le_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE r))
  filter_upwards [hm, self_mem_nhdsWithin] with s hs hrs
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs)
    (sub_nonneg.mpr (le_of_lt hrs))

private lemma exists_cost {K : Set E}
    (hK : IsCompact K) (hKn : K.Nonempty) (g : E → ℝ) (hg : ContinuousOn g K) :
    ∃ L : E → ℝ, Continuous L ∧ ConvexOn ℝ univ L ∧
      ∀ v, (∀ q ∈ K, ⟪v, q⟫_ℝ - g q ≤ L v) ∧
        ∃ q ∈ K, L v = ⟪v, q⟫_ℝ - g q := by
  have hex (v : E) := hK.exists_isMaxOn hKn
    (((toDual ℝ E v).continuous.continuousOn).sub hg)
  choose q hq hmax using hex
  let L (v : E) := ⟪v, q v⟫_ℝ - g (q v)
  have hle (v p : E) (hp : p ∈ K) : ⟪v, p⟫_ℝ - g p ≤ L v := by
    simpa [L, toDual_apply_apply] using hmax v hp
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have hdiff (v w : E) : L v - L w ≤ ‖v - w‖ * M := by
    calc
      L v - L w ≤ ⟪v - w, q v⟫_ℝ := by
        have := hle w (q v) (hq v)
        simp only [L] at *
        rw [inner_sub_left]
        linarith
      _ ≤ ‖v - w‖ * ‖q v‖ := real_inner_le_norm _ _
      _ ≤ ‖v - w‖ * M := mul_le_mul_of_nonneg_left (hM _ (hq _)) (norm_nonneg _)
  refine ⟨L, ?_, ⟨convex_univ, ?_⟩, fun v ↦ ⟨hle v, q v, hq v, rfl⟩⟩
  · apply LipschitzWith.continuous (K := Real.toNNReal M)
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [Real.dist_eq, dist_eq_norm, abs_le]
    have hMn : 0 ≤ M := hKn.elim fun p hp ↦ (norm_nonneg p).trans (hM p hp)
    rw [Real.coe_toNNReal M hMn]
    rw [mul_comm M]
    have hrev := hdiff w v
    rw [norm_sub_rev w v] at hrev
    exact ⟨by linarith, hdiff v w⟩
  · intro v hv w hw a b ha hb hab
    have hv' := hle v (q (a • v + b • w)) (hq _)
    have hw' := hle w (q (a • v + b • w)) (hq _)
    change L (a • v + b • w) ≤ a * L v + b * L w
    dsimp only [L] at *
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [mul_le_mul_of_nonneg_left hv' ha, mul_le_mul_of_nonneg_left hw' hb,
      congrArg (fun s : ℝ ↦ s * g (q (a • v + b • w))) hab]

/-- For a local inverse gradient with a convex dual value, the inverse vector supports
the dual value wherever the gradient stays in the compact dual set. -/
private lemma supports_of_local_value
    (φ g : E → ℝ) (P : E → E) {D K : Set E} (hD : IsOpen D)
    (hgrad : ∀ z ∈ D, HasGradientAt φ (P z) z)
    (hinj : InjOn P D) (hmap : MapsTo P D K)
    (hval : ∀ z ∈ D, φ z = ⟪z, P z⟫_ℝ - g (P z))
    (hK : IsCompact K) (hg : ContinuousOn g K)
    {B : ℝ} (hB : 0 < B)
    (hsupp : ∀ p ∈ K, ∃ w ∈ closedBall (0 : E) B,
      ∀ q ∈ K, g p + ⟪w, q - p⟫_ℝ ≤ g q)
    {x : E} (hx : x ∈ D) :
    ∀ q ∈ K, g (P x) + ⟪x, q - P x⟫_ℝ ≤ g q := by
  obtain ⟨L, hL, hLconv, hcost⟩ := exists_cost hK ⟨P x, hmap hx⟩ g hg
  let V := closedBall (0 : E) B
  have hzero : (0 : E) ∈ V := mem_closedBall_self hB.le
  have hpath : ∀ᶠ tz : ℝ × E in 𝓝 (0, 0),
      (1 + tz.1)⁻¹ • (x + tz.2) ∈ D := by
    have hc : ContinuousAt (fun tz : ℝ × E ↦ (1 + tz.1)⁻¹ • (x + tz.2)) (0, 0) :=
      ((continuousAt_const.add continuousAt_fst).inv₀ (by norm_num)).smul
        (continuousAt_const.add continuousAt_snd)
    exact hc.preimage_mem_nhds (by simpa using hD.mem_nhds hx)
  obtain ⟨δ, hδ, hpathδ⟩ := Metric.mem_nhds_iff.mp hpath
  let h : ℝ := δ / (2 * (B + 1))
  have hh : 0 < h := by dsimp [h]; positivity
  have hhδ : h < δ := by
    dsimp [h]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  have hhB : h * B ≤ δ / 2 := by
    dsimp [h]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hpaths {a : E} (ha : ‖a - x‖ < δ / 2) {v : E} (hv : v ∈ V)
      {t : ℝ} (ht : t ∈ Icc 0 h) : ray a v t ∈ D := by
    have hm : (t, a - x + t • v) ∈ ball ((0 : ℝ), (0 : E)) δ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_of_nonneg ht.1,
        dist_zero_right]
      refine ⟨ht.2.trans_lt hhδ, (norm_add_le _ _).trans_lt ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hv' : ‖v‖ ≤ B := by simpa [V, mem_closedBall, dist_zero_right] using hv
      linarith [mul_le_mul ht.2 hv' (norm_nonneg _) hh.le]
    have hr := hpathδ hm
    change (1 + t)⁻¹ • (x + (a - x + t • v)) ∈ D at hr
    rw [show x + (a - x + t • v) = a + t • v by abel] at hr
    exact hr
  have hstart : ‖x - x‖ < δ / 2 := by simpa using half_pos hδ
  have hder {a v : E} (ha : ‖a - x‖ < δ / 2) (hv : v ∈ V) {t : ℝ}
      (ht : t ∈ Icc 0 h) :
      HasDerivAt (perspective φ a v)
        (⟪v, P (ray a v t)⟫_ℝ - g (P (ray a v t))) t := by
    have hz := hpaths ha hv ht
    convert hasDerivAt_perspective φ a v (by linarith [ht.1]) (hgrad _ hz) using 1
    rw [hval _ hz, inner_sub_right, real_inner_comm v (P _), real_inner_comm (ray a v t) (P _)]
    ring
  -- The conjugate cost bounds the time derivative along every admissible straight path.
  have hseg {a v : E} (ha : ‖a - x‖ < δ / 2) (hv : v ∈ V) :
      perspective φ a v h - h * L v ≤ φ a := by
    let k (t : ℝ) := perspective φ a v t - t * L v
    have hd {t : ℝ} (ht : t ∈ Icc 0 h) :=
      (hder ha hv ht).sub ((hasDerivAt_id t).mul_const (L v))
    have hm : AntitoneOn k (Icc 0 h) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
      · exact fun t ht ↦ (hd ht).continuousAt.continuousWithinAt
      · exact fun t ht ↦ (hd (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hd' : HasDerivAt k _ t := hd (interior_subset ht)
        rw [hd'.deriv]
        simpa using (sub_nonpos.mpr ((hcost v).1 _ (hmap (hpaths ha hv (interior_subset ht)))))
    simpa [k, perspective, ray] using hm (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le) hh.le
  let J (t : ℝ) (v : E) := perspective φ x v t - t * L v
  have hcont : ContinuousOn (fun tv : ℝ × E ↦ J tv.1 tv.2) (Icc 0 h ×ˢ V) := by
    intro tv ht
    have hn : 1 + tv.1 ≠ 0 := by linarith [ht.1.1]
    have hc : ContinuousAt (fun tv : ℝ × E ↦ ray x tv.2 tv.1) tv :=
      ((continuousAt_const.add continuousAt_fst).inv₀ hn).smul
        (continuousAt_const.add (continuousAt_fst.smul continuousAt_snd))
    have hs : ContinuousAt (fun tv : ℝ × E ↦ φ (ray x tv.2 tv.1)) tv :=
      ContinuousAt.comp (f := fun tv : ℝ × E ↦ ray x tv.2 tv.1)
        (hgrad _ (hpaths hstart ht.2 ht.1)).continuousAt hc
    exact (((continuousAt_const.add continuousAt_fst).mul hs).sub
      (continuousAt_fst.mul (hL.continuousAt.comp continuousAt_snd))).continuousWithinAt
  -- Moving an optimal velocity toward a supporting vector forces equality in the bound.
  have hstation {t : ℝ} (ht : t ∈ Icc 0 h) (htp : 0 < t)
      {v : E} (hv : v ∈ V) (hm : IsMaxOn (J t) V v) :
      L v = ⟪v, P (ray x v t)⟫_ℝ - g (P (ray x v t)) := by
    let p := P (ray x v t)
    have hz := hpaths hstart hv ht
    have hp : p ∈ K := hmap hz
    obtain ⟨w, hw, hsupport⟩ := hsupp p hp
    have hwL : L w = ⟪w, p⟫_ℝ - g p := by
      obtain ⟨q, hq, he⟩ := (hcost w).2
      have hs := hsupport q hq
      rw [inner_sub_right] at hs
      linarith [(hcost w).1 p hp]
    have hd := (hasDerivAt_perspective_vel φ x v (w - v) (by linarith) (hgrad _ hz)).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (t * (L w - L v)))
    have hm' : ∀ᶠ r : ℝ in 𝓝[>] 0,
        perspective φ x (v + r • (w - v)) t - r * (t * (L w - L v)) ≤
          perspective φ x (v + (0 : ℝ) • (w - v)) t - 0 * (t * (L w - L v)) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))]
        with r hr hr'
      have hrpos : 0 ≤ r := le_of_lt hr
      have hrlt : r ≤ 1 := le_of_lt hr'
      have he : v + r • (w - v) = (1 - r) • v + r • w := by module
      have hmem : v + r • (w - v) ∈ V := by
        rw [he]
        exact (convex_closedBall (0 : E) B) hv hw (sub_nonneg.mpr hrlt) hrpos (by ring)
      have hcv := hLconv.2 (mem_univ v) (mem_univ w) (sub_nonneg.mpr hrlt) hrpos (by ring)
      rw [← he] at hcv
      have hj := hm hmem
      change perspective φ x (v + r • (w - v)) t - t * L (v + r • (w - v)) ≤
        perspective φ x v t - t * L v at hj
      simp only [zero_smul, add_zero, zero_mul, sub_zero]
      change L (v + r • (w - v)) ≤ (1 - r) * L v + r * L w at hcv
      nlinarith [mul_le_mul_of_nonneg_left hcv htp.le]
    have hd' : HasDerivAt (fun r : ℝ ↦ perspective φ x (v + r • (w - v)) t -
        r * (t * (L w - L v))) _ 0 := hd
    have hle := deriv_nonpos_of_right_max hd' hm'
    change t * ⟪p, w - v⟫_ℝ - 1 * (t * (L w - L v)) ≤ 0 at hle
    rw [inner_sub_right, real_inner_comm w p, real_inner_comm v p] at hle
    have hle' : ⟪w, p⟫_ℝ - ⟪v, p⟫_ℝ ≤ L w - L v := by
      apply le_of_mul_le_mul_left _ htp
      linarith
    linarith [(hcost v).1 p hp]
  have hcompact : IsCompact (Icc 0 h ×ˢ V) := isCompact_Icc.prod (isCompact_closedBall _ _)
  -- A positive time tilt forces a maximizer to occur at the terminal time.
  have hterminal (ε : ℝ) (hε : 0 < ε) : ∃ v ∈ V, φ x ≤ J h v + ε * h := by
    let f (tv : ℝ × E) := J tv.1 tv.2 + ε * tv.1
    obtain ⟨⟨t, v⟩, ht, hm⟩ := hcompact.exists_isMaxOn
      ⟨(0, 0), left_mem_Icc.mpr hh.le, hzero⟩
      (hcont.add (continuous_const.mul continuous_fst).continuousOn : ContinuousOn f _)
    have htd : t ∈ Icc 0 h := ht.1
    have hv : v ∈ V := ht.2
    have htmax : t = h := by
      by_contra! hne
      have hlt := lt_of_le_of_ne htd.2 hne
      have hpositive {w : E} (hw : w ∈ V)
          (heq : L w = ⟪w, P (ray x w t)⟫_ℝ - g (P (ray x w t)))
          (hmax : f (t, w) = f (t, v)) : False := by
        have hd := ((hder hstart hw htd).sub ((hasDerivAt_id t).mul_const (L w))).add
          ((hasDerivAt_id t).const_mul ε)
        have hr : ∀ᶠ r in 𝓝[>] t, f (r, w) ≤ f (t, w) := by
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with r hr hr'
          rw [hmax]
          exact hm (show (r,w) ∈ Icc 0 h ×ˢ V from ⟨⟨htd.1.trans (le_of_lt hr), le_of_lt hr'⟩, hw⟩)
        have hneg := deriv_nonpos_of_right_max hd hr
        rw [heq] at hneg
        linarith
      by_cases ht0 : t = 0
      · have hp : P x ∈ K := hmap hx
        obtain ⟨w, hw, hs⟩ := hsupp (P x) hp
        refine hpositive hw ?_ ?_
        · have hr : ray x w t = x := by simp [ray, ht0]
          rw [hr]
          obtain ⟨q, hq, hqeq⟩ := (hcost w).2
          have hs' := hs q hq
          rw [inner_sub_right] at hs'
          linarith [(hcost w).1 (P x) hp]
        · simp [f, J, perspective, ray, ht0]
      · refine hpositive hv (hstation htd (lt_of_le_of_ne htd.1 (Ne.symm ht0)) hv ?_) rfl
        intro w hw
        have hm' := hm (show (t,w) ∈ Icc 0 h ×ˢ V from ⟨htd, hw⟩)
        change J t w + ε * t ≤ J t v + ε * t at hm'
        exact (add_le_add_iff_right (ε * t)).mp hm'
    have hm' := hm (show (0, (0:E)) ∈ Icc 0 h ×ˢ V from ⟨left_mem_Icc.mpr hh.le, hzero⟩)
    refine ⟨v, hv, ?_⟩
    simpa [f, J, perspective, ray, htmax] using hm'
  obtain ⟨v, hv, hm⟩ := (isCompact_closedBall (0 : E) B).exists_isMaxOn ⟨0, hzero⟩
    (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hw ↦ ⟨right_mem_Icc.mpr hh.le, hw⟩))
  have heq : J h v = φ x := by
    refine le_antisymm (hseg hstart hv) ?_
    by_contra! hlt
    have he : 0 < (φ x - J h v) / (2 * h) := by positivity
    obtain ⟨w, hw, hle⟩ := hterminal _ he
    have hm' := hm hw
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hh.ne'] at hle
    change J h w ≤ J h v at hm'
    linarith
  -- Translating the maximizing path gives a stationary difference at its starting point.
  have hend : ray x v h = x := by
    have hz := hpaths hstart hv (right_mem_Icc.mpr hh.le)
    apply hinj hz hx
    let w := P (ray x v h) - P x
    have hd := (hasDerivAt_perspective_start φ x v w (by linarith) (hgrad _ hz)).sub
      ((hgrad x hx).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x) (by simp))
    have hlo : IsLocalMax (fun r : ℝ ↦ perspective φ (x + r • w) v h - φ (x + r • w)) 0 := by
      have hevent : ∀ᶠ r : ℝ in 𝓝 0, ‖x + r • w - x‖ < δ / 2 := by
        have hc : Continuous fun r : ℝ ↦ ‖x + r • w - x‖ := by fun_prop
        exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using half_pos hδ)
      filter_upwards [hevent] with r hr
      have hi := hseg hr hv
      change perspective φ x v h - h * L v = φ x at heq
      simp only [zero_smul, add_zero]
      linarith
    have hinner := hlo.hasDerivAt_eq_zero hd
    simp only [toDual_apply_apply, one_smul, ← inner_sub_left] at hinner
    change ⟪w, w⟫_ℝ = 0 at hinner
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)
  have hvx : v = x := by
    have hn : (1 + h) ≠ 0 := by linarith
    have he := congrArg (fun z : E ↦ (1 + h) • z) hend
    simp only [ray, smul_smul, mul_inv_cancel₀ hn, one_smul, add_smul] at he
    exact (smul_right_injective E hh.ne') (add_left_cancel he)
  have hLv : L x = φ x := by
    change (1 + h) * φ (ray x v h) - h * L v = φ x at heq
    rw [hend, hvx] at heq
    nlinarith
  intro q hq
  have hc := (hcost x).1 q hq
  rw [hLv, hval _ hx] at hc
  rw [inner_sub_right]
  linarith

variable {d : ℕ}

/-- If `F` is the gradient of `φ` near `x₀ ∈ C ∩ F.source` and the restricted
conjugate agrees near `F x₀` with the finite value `inner ℝ (F.symm y) y - φ (F.symm y)`,
then the real part of the conjugate is Fréchet differentiable there with gradient
`F.symm y`. The real-valued representation supplies the required local finiteness. -/
theorem hasGradientAt_conjugateFunctionalToReal_of_localInverse
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (F :
      OpenPartialHomeomorph (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hx₀C : x₀ ∈ C)
    (hx₀ : x₀ ∈ F.source)
    (hφ : ∀ᶠ x in 𝓝 x₀, HasGradientAt φ (F x) x)
    (hrepr : ∀ᶠ y in 𝓝 (F x₀),
      conjugateFunctional C φ y =
        ((inner ℝ (F.symm y) y - φ (F.symm y) : ℝ) : EReal)) :
    ∀ᶠ y in 𝓝 (F x₀),
      HasGradientAt (fun y ↦ (conjugateFunctional C φ y).toReal) (F.symm y) y := by
  let G := conjugateFunctional C φ
  let g (y : EuclideanSpace ℝ (Fin d)) := (G y).toReal
  have hconv : is_convex_function G := by
    dsimp [G]
    rw [restricted_eq_primal]
    exact conjugate_function_convex _
  have hnebot (y : EuclideanSpace ℝ (Fin d)) : G y ≠ ⊥ := by
    have hle : ((inner ℝ x₀ y - φ x₀ : ℝ) : EReal) ≤ G y :=
      le_sSup (mem_image_of_mem _ hx₀C)
    exact ne_of_gt (EReal.bot_lt_coe _ |>.trans_le hle)
  obtain ⟨U, hrep, hU, hy₀⟩ := _root_.eventually_nhds_iff.mp hrepr
  change ∀ y ∈ U, G y = _ at hrep
  have hdom : U ⊆ effective_domain G := by
    intro y hy
    rw [mem_effective_domain, hrep y hy]
    exact EReal.coe_lt_top _
  have hint : U ⊆ interior (effective_domain G) := interior_maximal hdom hU
  have hproper : IsProperExtendedRealFunction G := ⟨hnebot, F x₀, hdom hy₀⟩
  have hcoe {y} (hy : y ∈ U) : (g y : EReal) = G y :=
    EReal.coe_toReal (mem_effective_domain_iff_ne_top.mp (hdom hy)) (hnebot y)
  have hval {y} (hy : y ∈ U) : g y = inner ℝ (F.symm y) y - φ (F.symm y) := by
    change (G y).toReal = _
    rw [hrep y hy, EReal.toReal_coe]
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hy₀)
  let K := closedBall (F x₀) (r / 2)
  have hKU : K ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hrU
  have hK : IsCompact K := isCompact_closedBall _ _
  have hgc : ContinuousOn g K := by
    have hconv' := convexOn_toReal_of_is_convex_function hconv (fun y _ ↦ hnebot y)
    exact hconv'.continuousOn_interior.mono (hKU.trans hint)
  obtain ⟨B, hB, hbound⟩ :=
    exists_pos_subgradient_norm_bound_of_isCompact_subset_interior G K hproper hconv hK
      (hKU.trans hint)
  have hsupp : ∀ p ∈ K, ∃ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) B,
      ∀ q ∈ K, g p + ⟪w, q - p⟫_ℝ ≤ g q := by
    intro p hp
    obtain ⟨l, hl⟩ := strongDualSubdifferential_nonempty_at_interior_point G hconv (hint (hKU hp))
    obtain ⟨w, rfl⟩ := (toDual ℝ (EuclideanSpace ℝ (Fin d))).surjective l
    refine ⟨w, ?_, ?_⟩
    · simpa [mem_closedBall, dist_zero_right] using hbound hp hl
    · intro q hq
      have hh := pointwise_subgradient_bound_on_effective_domain G hl (hdom (hKU hq))
      rwa [← hcoe (hKU hp), ← hcoe (hKU hq), toDual_apply_apply, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hh
  have hev : ∀ᶠ x in 𝓝 x₀, HasGradientAt φ (F x) x ∧ x ∈ F.source ∧ F x ∈ K := by
    have hKnh : K ∈ 𝓝 (F x₀) := closedBall_mem_nhds _ (half_pos hr)
    filter_upwards [hφ, F.open_source.mem_nhds hx₀, (F.continuousAt hx₀).preimage_mem_nhds hKnh]
      with x h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨D, hDsub, hD, hxD⟩ := _root_.eventually_nhds_iff.mp hev
  have hmap : MapsTo F D K := fun _ hx ↦ (hDsub _ hx).2.2
  have hDs : D ⊆ F.source := fun _ hx ↦ (hDsub _ hx).2.1
  have hDsupp (x) (hx : x ∈ D) : ∀ q ∈ K, g (F x) + ⟪x, q - F x⟫_ℝ ≤ g q := by
    refine supports_of_local_value φ g F hD (fun z hz ↦ (hDsub _ hz).1)
      (F.injOn.mono hDs) hmap ?_ hK hgc hB hsupp hx
    intro z hz
    have hv := hval (hKU (hmap hz))
    rw [F.left_inv (hDs hz)] at hv
    linarith
  have hyT := F.map_source hx₀
  have hpre : ∀ᶠ y in 𝓝 (F x₀), y ∈ F.target ∧ F.symm y ∈ D := by
    have hc := (F.continuousAt_symm hyT).preimage_mem_nhds
      (show D ∈ 𝓝 (F.symm (F x₀)) by simpa [F.left_inv hx₀] using hD.mem_nhds hxD)
    exact Filter.Eventually.and (F.open_target.mem_nhds hyT) hc
  have hs (y) (hy : y ∈ F.target ∧ F.symm y ∈ D) :
      y ∈ K ∧ ∀ q ∈ K, g y + ⟪F.symm y, q - y⟫_ℝ ≤ g q := by
    simpa only [F.right_inv hy.1] using And.intro (hmap hy.2) (hDsupp _ hy.2)
  refine (Filter.Eventually.eventually_nhds hpre).mono ?_
  intro y hy
  have hy' := hy.self_of_nhds
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hclose : ContinuousAt (fun z ↦ ‖F.symm z - F.symm y‖) y :=
    ((F.continuousAt_symm hy'.1).sub continuousAt_const).norm
  filter_upwards [hy, hclose.eventually_lt continuousAt_const (by simpa using hε)]
    with z hz hc
  have hl := (hs y hy').2 z (hs z hz).1
  have hu := (hs z hz).2 y (hs y hy').1
  have hr₀ : 0 ≤ g z - g y - ⟪F.symm y, z - y⟫_ℝ := by linarith
  have hr₁ : g z - g y - ⟪F.symm y, z - y⟫_ℝ ≤ ⟪F.symm z - F.symm y, z - y⟫_ℝ := by
    rw [inner_sub_left]
    have he : ⟪F.symm z, y - z⟫_ℝ = -⟪F.symm z, z - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    rw [he] at hu
    linarith
  calc
    ‖g z - g y - ⟪F.symm y, z - y⟫_ℝ‖ =
        g z - g y - ⟪F.symm y, z - y⟫_ℝ := Real.norm_of_nonneg hr₀
    _ ≤ ⟪F.symm z - F.symm y, z - y⟫_ℝ := hr₁
    _ ≤ ‖F.symm z - F.symm y‖ * ‖z - y‖ := real_inner_le_norm _ _
    _ ≤ ε * ‖z - y‖ := mul_le_mul_of_nonneg_right hc.le (norm_nonneg _)

end ConvexAnalysis
