/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Meromorphic.Path
import ReasLib.Analysis.Complex.RectangularContour.Basic
import ReasLib.Analysis.Meromorphic.Residue

/-!
# Residues inside a rectangle

A meromorphic function can have exceptional values on the boundary. Passing
to normal form preserves each integral and each punctured germ. For a finite
set of poles we remove one at a time, retaining the integral of its simple
fraction. The derivative part has a single-valued primitive along every edge.
-/

open Complex Classical Real Topology Filter Set MeasureTheory Asymptotics
open scoped Interval

variable {z w p : ℂ} {f : ℂ → ℂ}

lemma horizontalPath_not_eventuallyConst (h : ℝ) (x : ℝ) :
    ¬Filter.EventuallyConst (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) (nhds x) := by
  intro hc
  obtain ⟨c, hc⟩ := Filter.eventuallyConst_iff_exists_eventuallyEq.1 hc
  have hpath : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((h : ℂ) * Complex.I)
  have hconst : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) 0 x :=
    (hasDerivAt_const x c).congr_of_eventuallyEq hc
  exact one_ne_zero (hpath.unique hconst)

-- Non-constancy of vertical paths `y ↦ r + y * I`.
lemma verticalPath_not_eventuallyConst (r : ℝ) (x : ℝ) :
    ¬Filter.EventuallyConst (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) (nhds x) := by
  intro hc
  obtain ⟨c, hc⟩ := Filter.eventuallyConst_iff_exists_eventuallyEq.1 hc
  have hpath : HasDerivAt (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) Complex.I x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I).const_add (r : ℂ)
  have hconst : HasDerivAt (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) 0 x :=
    (hasDerivAt_const x c).congr_of_eventuallyEq hc
  exact Complex.I_ne_zero (hpath.unique hconst)

theorem MeromorphicOn.intervalIntegrable_horizontal {U : Set ℂ} {a b c : ℝ}
    (hf : MeromorphicOn f U) (hm : ∀ t ∈ uIcc a b, ↑t + ↑c * I ∈ U)
    (ho : ∀ t ∈ uIcc a b, 0 ≤ meromorphicOrderAt f (↑t + ↑c * I)) :
    IntervalIntegrable (fun t : ℝ ↦ f (↑t + ↑c * I)) volume a b :=
  hf.intervalIntegrable_comp (a := a) (b := b) (φ := fun t : ℝ ↦ (t : ℂ) + (c : ℂ) * I)
    (fun t _ ↦ (Complex.ofRealCLM.analyticAt t).add analyticAt_const)
    (fun t _ ↦ horizontalPath_not_eventuallyConst c t) (fun {_} ht ↦ hm _ ht) ho

theorem MeromorphicOn.intervalIntegrable_vertical {U : Set ℂ} {a b c : ℝ}
    (hf : MeromorphicOn f U) (hm : ∀ t ∈ uIcc a b, ↑c + ↑t * I ∈ U)
    (ho : ∀ t ∈ uIcc a b, 0 ≤ meromorphicOrderAt f (↑c + ↑t * I)) :
    IntervalIntegrable (fun t : ℝ ↦ f (↑c + ↑t * I)) volume a b :=
  hf.intervalIntegrable_comp (a := a) (b := b) (φ := fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * I)
    (fun t _ ↦ analyticAt_const.add ((Complex.ofRealCLM.analyticAt t).mul analyticAt_const))
    (fun t _ ↦ verticalPath_not_eventuallyConst c t) (fun {_} ht ↦ hm _ ht) ho

-- Helper for horizontal integral congruence on codiscrete set
private lemma HIntegral_congr_codiscreteWithin {f g : ℂ → ℂ} {R : Set ℂ} {a b c : ℝ}
    (h_eq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    (hmaps : ∀ x ∈ Set.uIcc a b, (↑x + ↑c * Complex.I) ∈ R) :
    HIntegral f a b c = HIntegral g a b c := by
  unfold HIntegral
  apply intervalIntegral.integral_congr_ae_restrict
  exact ae_eq_of_codiscreteWithin_along_path h_eq
    (by intro x _; exact (Complex.ofRealCLM.analyticAt x).add analyticAt_const)
    (fun x _ ↦ horizontalPath_not_eventuallyConst c x) hmaps

-- Helper for vertical integral congruence on codiscrete set
private lemma VIntegral_congr_codiscreteWithin {f g : ℂ → ℂ} {R : Set ℂ} {c a b : ℝ}
    (h_eq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    (hmaps : ∀ y ∈ Set.uIcc a b, (↑c + ↑y * Complex.I) ∈ R) :
    VIntegral f c a b = VIntegral g c a b := by
  unfold VIntegral; simp only [smul_eq_mul]; congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  exact ae_eq_of_codiscreteWithin_along_path h_eq
    (by intro y _; exact analyticAt_const.add ((Complex.ofRealCLM.analyticAt y).mul analyticAt_const))
    (fun x _ ↦ verticalPath_not_eventuallyConst c x) hmaps

-- At the boundary, `f` and its normal-form representative differ only at a discrete set
-- of poles, so their boundary integrals coincide.
private lemma rectangleIntegral'_toMeromorphicNFOn_eq {f : ℂ → ℂ} {z w : ℂ}
    (f_mero : MeromorphicOn f (Rectangle z w)) :
    RectangleIntegral' f z w = RectangleIntegral' (toMeromorphicNFOn f (Rectangle z w)) z w := by
  classical
  let R : Set ℂ := Rectangle z w
  let fNF : ℂ → ℂ := toMeromorphicNFOn f R
  have h_eq : {s : ℂ | f s = fNF s} ∈ Filter.codiscreteWithin R := by
    simpa [Filter.EventuallyEq, Filter.Eventually, fNF] using
      (toMeromorphicNFOn_eqOn_codiscrete (f := f) (U := R) f_mero)
  have hbot := HIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_left_im z w)
  have htop := HIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_right_im z w)
  have hright := VIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_right_re z w)
  have hleft := VIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_left_re z w)
  unfold RectangleIntegral'; congr 1; unfold RectangleIntegral
  rw [hbot, htop, hright, hleft]

lemma rectangle_mem_nhds_of_interior {z w p : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (hpR : p ∈ Rectangle z w) (hpnot : p ∉ RectangleBorder z w) :
    Rectangle z w ∈ nhds p := by
  rw [mem_Rect zRe_le_wRe zIm_le_wIm] at hpR
  have hp_re_left : z.re < p.re :=
    lt_of_le_of_ne hpR.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.2.2.1, hpR.2.2.2, zIm_le_wIm, mem_reProdIm])
  have hp_re_right : p.re < w.re :=
    lt_of_le_of_ne hpR.2.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.2.2.1, hpR.2.2.2, zIm_le_wIm, mem_reProdIm])
  have hp_im_left : z.im < p.im :=
    lt_of_le_of_ne hpR.2.2.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.1, hpR.2.1, zRe_le_wRe, mem_reProdIm])
  have hp_im_right : p.im < w.im :=
    lt_of_le_of_ne hpR.2.2.2 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.1, hpR.2.1, zRe_le_wRe, mem_reProdIm])
  rw [rectangle_mem_nhds_iff, mem_reProdIm, Set.uIoo_of_le zRe_le_wRe, Set.uIoo_of_le zIm_le_wIm]
  exact ⟨⟨hp_re_left, hp_re_right⟩, ⟨hp_im_left, hp_im_right⟩⟩

/-- A primitive need only be analytic near the boundary. Singularities in
the interior do not affect this cancellation. -/
theorem RectangleIntegral.deriv_eq_zero (hf : AnalyticOnNhd ℂ f (RectangleBorder z w)) :
    RectangleIntegral (deriv f) z w = 0 := by
  have hc : ContinuousOn (deriv f) (RectangleBorder z w) :=
    fun _ hx ↦ (hf _ hx).deriv.continuousAt.continuousWithinAt
  have h (a : ℝ) (ha : MapsTo (fun x : ℝ ↦ (x : ℂ) + a * I) [[z.re, w.re]]
      (RectangleBorder z w)) :
      HIntegral (deriv f) z.re w.re a = f (w.re + a * I) - f (z.re + a * I) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ f (x + a * I)) _
      ((hc.comp (by fun_prop) ha).intervalIntegrable)
    intro x hx
    simpa [Function.comp_def] using! ((hf _ (ha hx)).differentiableAt.hasDerivAt.comp x
      ((hasDerivAt_id x).ofReal_comp.add_const ((a : ℂ) * I)))
  have v (a : ℝ) (ha : MapsTo (fun y : ℝ ↦ (a : ℂ) + y * I) [[z.im, w.im]]
      (RectangleBorder z w)) :
      VIntegral (deriv f) a z.im w.im = f (a + w.im * I) - f (a + z.im * I) := by
    rw [VIntegral, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ ↦ f (a + y * I)) _
      ((hc.comp (by fun_prop) ha).intervalIntegrable.const_mul I)
    intro y hy
    simpa [Function.comp_def, mul_comm] using! ((hf _ (ha hy)).differentiableAt.hasDerivAt.comp y
      (((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (a : ℂ)))
  rw [RectangleIntegral, h _ (mapsTo_rectangleBorder_left_im z w),
    h _ (mapsTo_rectangleBorder_right_im z w), v _ (mapsTo_rectangleBorder_right_re z w),
    v _ (mapsTo_rectangleBorder_left_re z w)]
  abel

private theorem rectangleIntegral'_add {g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (RectangleBorder z w))
    (hg : AnalyticOnNhd ℂ g (RectangleBorder z w)) :
    RectangleIntegral' (f + g) z w = RectangleIntegral' f z w + RectangleIntegral' g z w := by
  rw [RectangleIntegral', RectangleBorderIntegrable.add
    hf.continuousOn.rectangleBorder_integrable hg.continuousOn.rectangleBorder_integrable,
    smul_add]

/-- Allow the finite set to contain regular points, so zero residues need no
separate bookkeeping when multiplying by an analytic weight. -/
theorem rectangleIntegral'_eq_sum_of_analytic_off_finset
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im) (S : Finset ℂ)
    (hint : ∀ p ∈ S, Rectangle z w ∈ 𝓝 p)
    (hm : ∀ p ∈ S, MeromorphicAt f p)
    (ha : ∀ p ∈ Rectangle z w, p ∉ S → AnalyticAt ℂ f p) :
    RectangleIntegral' f z w = ∑ p ∈ S, residue f p := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have hf : HolomorphicOn f (Rectangle z w) :=
      fun p hp ↦ (ha p hp (Finset.notMem_empty _)).differentiableAt.differentiableWithinAt
    rw [RectangleIntegral', hf.vanishesOnRectangle Subset.rfl, smul_zero, Finset.sum_empty]
  | @insert p S hp ih =>
    have hpR := hint p (Finset.mem_insert_self ..)
    have hpB := not_mem_rectangleBorder_of_rectangle_mem_nhds hpR
    have hne (x : ℂ) (hx : x ∈ RectangleBorder z w) : x ≠ p := ne_of_mem_of_not_mem hx hpB
    obtain ⟨g, G, hg, hG, he⟩ := (hm p (Finset.mem_insert_self ..)).exists_residue_expansion
    let L : ℂ → ℂ := fun x ↦ residue f p / (x - p)
    let P := L + deriv G
    let H := Function.update (f - P) p (g p)
    have hL (x : ℂ) (hx : x ≠ p) : AnalyticAt ℂ L x := by
      unfold L
      fun_prop (disch := exact sub_ne_zero.mpr hx)
    have hP (x : ℂ) (hx : x ≠ p) : AnalyticAt ℂ P x :=
      (hL x hx).add (hG x hx).deriv
    have hH (x : ℂ) (hx : x ≠ p) : H =ᶠ[𝓝 x] f - P := by
      filter_upwards [isOpen_ne.mem_nhds hx] with t ht
      exact Function.update_of_ne ht _ _
    have hreg (x) (hx : x ∈ Rectangle z w) (hxS : x ∉ S) : AnalyticAt ℂ H x := by
      by_cases hxp : x = p
      · subst x
        refine hg.congr ?_
        filter_upwards [eventually_nhdsWithin_iff.mp he] with t ht
        rcases eq_or_ne t p with rfl | htp
        · simp [H]
        rw [show H t = (f - P) t from Function.update_of_ne htp _ _, Pi.sub_apply, ht htp]
        exact (add_sub_cancel_right _ _).symm
      exact ((ha x hx (by simp [hxp, hxS])).sub (hP x hxp)).congr (hH x hxp).symm
    have hres (x) (hx : x ∈ S) : residue H x = residue f x := by
      have hn : x ≠ p := ne_of_mem_of_not_mem hx hp
      rw [residue_congr ((hH x hn).filter_mono nhdsWithin_le_nhds)]
      exact (hm x (Finset.mem_insert_of_mem hx)).residue_sub_analytic (hP x hn)
    have hmero (x) (hx : x ∈ S) : MeromorphicAt H x := by
      have hn : x ≠ p := ne_of_mem_of_not_mem hx hp
      exact ((hm x (Finset.mem_insert_of_mem hx)).sub (hP x hn).meromorphicAt).congr
        ((hH x hn).symm.filter_mono nhdsWithin_le_nhds)
    have hHB : AnalyticOnNhd ℂ H (RectangleBorder z w) := fun x hx ↦
      hreg x (rectangleBorder_subset_rectangle z w hx) fun hxs ↦
        not_mem_rectangleBorder_of_rectangle_mem_nhds (hint x (Finset.mem_insert_of_mem hxs)) hx
    have hGB : AnalyticOnNhd ℂ G (RectangleBorder z w) := fun x hx ↦ hG x (hne x hx)
    have hdecomp : EqOn f (H + P) (RectangleBorder z w) := by
      intro x hx
      rw [Pi.add_apply, (hH x (hne x hx)).eq_of_nhds, Pi.sub_apply, sub_add_cancel]
    have hval : RectangleIntegral' P z w = residue f p := by
      rw [show P = L + deriv G from rfl, rectangleIntegral'_add
        (fun x hx ↦ hL x (hne x hx)) (fun x hx ↦ (hGB x hx).deriv),
        show RectangleIntegral' L z w = residue f p from ResidueTheoremInRectangle hre him hpR,
        RectangleIntegral', RectangleIntegral.deriv_eq_zero hGB, smul_zero, add_zero]
    rw [RectangleIntegral'_congr hdecomp, rectangleIntegral'_add hHB (fun x hx ↦ hP x (hne x hx)),
      ih (fun x hx ↦ hint x (Finset.mem_insert_of_mem hx)) hmero hreg, hval,
      Finset.sum_insert hp, add_comm]
    exact congrArg (_ + ·) (Finset.sum_congr rfl hres)

/-- A list of possible poles suffices. Values at removable singularities
on the contour can be arbitrary. -/
theorem rectangleIntegral'_eq_sum_of_order_nonneg_off_finset
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im) (hf : MeromorphicOn f (Rectangle z w))
    (S : Finset ℂ) (hint : ∀ p ∈ S, Rectangle z w ∈ 𝓝 p)
    (hreg : ∀ p ∈ Rectangle z w, p ∉ S → 0 ≤ meromorphicOrderAt f p) :
    RectangleIntegral' f z w = ∑ p ∈ S, residue f p := by
  rw [rectangleIntegral'_toMeromorphicNFOn_eq hf, rectangleIntegral'_eq_sum_of_analytic_off_finset
    hre him S hint]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    exact residue_congr (hf.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_of_mem_nhds (hint p hp)))
  · exact fun p hp ↦ (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := Rectangle z w)
      (mem_of_mem_nhds (hint p hp))).meromorphicAt
  · intro p hp hpS
    apply (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := Rectangle z w)
      hp).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_toMeromorphicNFOn hf hp]
    exact hreg p hp hpS

/-- On a compact domain the poles of a meromorphic function form a finite set. -/
theorem MeromorphicOn.finite_poles {K : Set ℂ} (hf : MeromorphicOn f K) (hK : IsCompact K) :
    (K ∩ {z | meromorphicOrderAt f z < 0}).Finite := by
  refine (hK.finite_sdiff_of_mem_codiscreteWithin hf.analyticAt_mem_codiscreteWithin).subset ?_
  exact fun _ hx ↦ ⟨hx.1, fun ha ↦ (not_lt_of_ge (AnalyticAt.meromorphicOrderAt_nonneg ha)) hx.2⟩

/-- The residue theorem for a rectangle. Compactness supplies finiteness,
and poles of any finite order are allowed. -/
theorem RectangleIntegral'_eq_sumResiduesIn
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hf : MeromorphicOn f (Rectangle z w))
    (hb : Disjoint (RectangleBorder z w) {p | meromorphicOrderAt f p < 0}) :
    RectangleIntegral' f z w =
      sumResiduesIn f (Rectangle z w ∩ {p | meromorphicOrderAt f p < 0}) := by
  have hfin := hf.finite_poles (IsCompact.reProdIm isCompact_uIcc isCompact_uIcc)
  rw [sumResiduesIn_eq_finset_of_finite hfin]
  refine rectangleIntegral'_eq_sum_of_order_nonneg_off_finset hre him hf _ ?_ ?_
  · intro p hp
    obtain ⟨hR, ho⟩ := hfin.mem_toFinset.mp hp
    exact rectangle_mem_nhds_of_interior hre him hR (Set.disjoint_right.mp hb ho)
  · intro p hp hnp
    exact le_of_not_gt fun ho ↦ hnp (hfin.mem_toFinset.mpr ⟨hp, ho⟩)
lemma sumResiduesIn_inter_eq_of_set_eq {F : ℂ → ℂ} {Rn S2 P : Set ℂ}
    (h_set_eq : Rn ∩ P = S2 ∩ P)
    (h_residue_zero : ∀ s ∈ S2, s ∉ P → residue F s = 0) :
    sumResiduesIn F (Rn ∩ P) = sumResiduesIn F S2 := by
  rw [sumResiduesIn, sumResiduesIn, tsum_subtype, tsum_subtype]
  apply tsum_congr
  intro s
  by_cases hs_S2 : s ∈ S2
  · by_cases hs_pole : s ∈ P
    · have hs_rect_pole : s ∈ Rn ∩ P := h_set_eq.symm ▸ ⟨hs_S2, hs_pole⟩
      simp [hs_S2, hs_rect_pole]
    · have hs_not_rect_pole : s ∉ Rn ∩ P := fun hs => hs_pole hs.2
      have hres0 : residue F s = 0 := h_residue_zero s hs_S2 hs_pole
      simp [hs_S2, hs_not_rect_pole, hres0]
  · have hs_not_rect_pole : s ∉ Rn ∩ P := fun hs => hs_S2 (h_set_eq ▸ hs).1
    simp [hs_S2, hs_not_rect_pole]
