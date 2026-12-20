/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Complex.RectangularContour.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Asymptotics Complex ComplexConjugate Topology Filter Real MeasureTheory Set

open scoped Interval

/-!
# Displacing a vertical contour

The height-truncated identity needs absolute integrability on just one edge.
-/

@[blueprint
  (title := "RectangleIntegral-tendsTo-VerticalIntegral")
  (statement := /--
  Let $\sigma,\sigma' \in \mathbb{R}$, and $f : \mathbb{C} \to \mathbb{C}$ such that
  the vertical integrals $\int_{(\sigma)}f(s)ds$ and $\int_{(\sigma')}f(s)ds$ exist and
  the horizontal integral $\int_{(\sigma)}^{\sigma'}f(x + yi)dx$ vanishes as $y \to \pm \infty$.
  Then the limit of rectangle integrals
  $$\lim_{T\to\infty}\int_{\sigma-iT}^{\sigma'+iT}f(s)ds =
  \int_{(\sigma')}f(s)ds - \int_{(\sigma)}f(s)ds.$$
  -/)
  (proof := /-- Almost by definition. -/)
  (proofUses := ["RectangleIntegral"])
  (latexEnv := "lemma")]
lemma RectangleIntegral_tendsTo_VerticalIntegral {σ σ' : ℝ} {f : ℂ → ℂ}
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    Tendsto (fun (T : ℝ) ↦ RectangleIntegral f (σ - I * T) (σ' + I * T)) atTop
      (𝓝 (VerticalIntegral f σ' - VerticalIntegral f σ)) := by
  simp only [RectangleIntegral, sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
    mul_zero, sub_self, sub_zero, add_re, add_zero, sub_im, mul_im, one_mul, zero_add, zero_sub,
    add_im]
  apply Tendsto.sub
  · rewrite [← zero_add (VerticalIntegral _ _), ← zero_sub_zero]
    apply Tendsto.add <| Tendsto.sub (hbot.comp tendsto_neg_atTop_atBot) htop
    exact (intervalIntegral_tendsto_integral hright tendsto_neg_atTop_atBot tendsto_id).const_smul I
  · exact (intervalIntegral_tendsto_integral hleft tendsto_neg_atTop_atBot tendsto_id).const_smul I

lemma verticalIntegral_eq_verticalIntegral {σ σ' : ℝ} {f : ℂ → ℂ}
    (hf : HolomorphicOn f ([[σ, σ']] ×ℂ univ))
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    VerticalIntegral f σ = VerticalIntegral f σ' := by
  apply Eq.symm
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique (RectangleIntegral_tendsTo_VerticalIntegral hbot htop hleft hright)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun T ↦ Eq.symm ?_))
  exact integral_boundary_rect_eq_zero_of_differentiableOn f _ _
    (hf.mono fun z hrect ↦ ⟨by simpa using hrect.1, trivial⟩)

theorem VerticalIntegral'_eq_integral (f : ℂ → ℂ) (a : ℝ) :
    VerticalIntegral' f a =
      (1 / (2 * (π : ℂ))) * ∫ t : ℝ, f (a + t * I) := by
  simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul]
  field_simp

theorem tendsto_VIntegral' {a : ℝ} {f : ℂ → ℂ}
    (h : Integrable (fun t : ℝ ↦ f (a + t * I))) :
    Tendsto (fun T : ℝ ↦ VIntegral' f a (-T) T) atTop (𝓝 (VerticalIntegral' f a)) :=
  ((intervalIntegral_tendsto_integral h tendsto_neg_atTop_atBot tendsto_id).const_smul
    I).const_smul (1 / (2 * π * I) : ℂ)

/-- Passing to the difference does not require either vertical integral
to converge on its own. -/
theorem tendsto_VIntegral'_sub {a b : ℝ} {f : ℂ → ℂ} {A : ℂ}
    (hr : Tendsto (fun T : ℝ ↦ RectangleIntegral' f (a - T * I) (b + T * I)) atTop (𝓝 A))
    (hh : Tendsto (HIntegral f a b) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun T : ℝ ↦ VIntegral' f b (-T) T - VIntegral' f a (-T) T) atTop (𝓝 A) := by
  have h : Tendsto (HIntegral' f a b) (cocompact ℝ) (𝓝 0) := by
    simpa only [smul_zero] using! hh.const_smul (1 / (2 * π * I) : ℂ)
  have ht := (hr.add (h.mono_left atTop_le_cocompact)).sub
    ((h.mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot)
  rw [add_zero, sub_zero] at ht
  refine ht.congr fun T ↦ ?_
  rw [RectangleIntegral'_eq_edges, Function.comp_apply]
  abel

/-- The residue controls the jump even for truncated vertical lines.
The local hypothesis allows a removable singularity when A = 0. -/
theorem tendsto_VIntegral'_sub_of_simple_pole {a b : ℝ} {f : ℂ → ℂ} {p A : ℂ}
    (hp : p.re ∈ Ioo a b)
    (hf : HolomorphicOn f (Icc a b ×ℂ univ \ {p}))
    (hpole : (f - (fun s ↦ A / (s - p))) =O[𝓝[≠] p] (1 : ℂ → ℂ))
    (hh : Tendsto (HIntegral f a b) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun T : ℝ ↦ VIntegral' f b (-T) T - VIntegral' f a (-T) T) atTop (𝓝 A) := by
  refine tendsto_VIntegral'_sub (tendsto_const_nhds.congr' ?_) hh
  filter_upwards [eventually_gt_atTop |p.im|] with T hT
  have h := hp.1.trans hp.2
  have ht := lt_of_le_of_lt (abs_nonneg _) hT
  refine (ResidueTheoremOnRectangleWithSimplePole' ?_ ?_ ?_ ?_ hpole).symm
  · simpa using h.le
  · simp; linarith
  · rw [rectangle_mem_nhds_iff]
    simpa [mem_reProdIm, uIoo_of_lt h, uIoo_of_lt (show -T < T by linarith)] using And.intro hp (abs_lt.mp hT)
  · refine hf.mono (sdiff_subset_sdiff ?_ subset_rfl)
    intro z hz
    exact ⟨by simpa [uIcc_of_le h.le] using hz.1, trivial⟩

theorem VerticalIntegral'_sub_of_simple_pole {a b : ℝ} {f : ℂ → ℂ} {p A : ℂ}
    (hp : p.re ∈ Ioo a b)
    (hf : HolomorphicOn f (Icc a b ×ℂ univ \ {p}))
    (hpole : (f - (fun s ↦ A / (s - p))) =O[𝓝[≠] p] (1 : ℂ → ℂ))
    (hh : Tendsto (HIntegral f a b) (cocompact ℝ) (𝓝 0))
    (hl : Integrable (fun t : ℝ ↦ f (a + t * I)))
    (hr : Integrable (fun t : ℝ ↦ f (b + t * I))) :
    VerticalIntegral' f b - VerticalIntegral' f a = A :=
  tendsto_nhds_unique ((tendsto_VIntegral' hr).sub (tendsto_VIntegral' hl))
    (tendsto_VIntegral'_sub_of_simple_pole hp hf hpole hh)

@[blueprint
  (title := "RectangleIntegral-tendsTo-UpperU")
  (statement := /--
  Let $\sigma,\sigma' \in \mathbb{R}$, and $f : \mathbb{C} \to \mathbb{C}$ such that
  the vertical integrals $\int_{(\sigma)}f(s)ds$ and $\int_{(\sigma')}f(s)ds$ exist and
  the horizontal integral $\int_{(\sigma)}^{\sigma'}f(x + yi)dx$ vanishes as $y \to \pm \infty$.
  Then the limit of rectangle integrals
  $$\int_{\sigma+iT}^{\sigma'+iU}f(s)ds$$
  as $U\to\infty$ is the ``UpperUIntegral'' of $f$.
  -/)
  (proof := /-- Almost by definition. -/)
  (proofUses := ["RectangleIntegral", "UpperUIntegral"])
  (latexEnv := "lemma")]
lemma RectangleIntegral_tendsTo_UpperU {σ σ' T : ℝ} {f : ℂ → ℂ}
    (htop : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    Tendsto (fun (U : ℝ) ↦ RectangleIntegral f (σ + I * T) (σ' + I * U)) atTop
      (𝓝 (UpperUIntegral f σ σ' T)) := by
  have h_re  (s : ℝ) (t : ℝ) : (s  + I * t).re = s  := by simp
  have h_im  (s : ℝ) (t : ℝ) : (s  + I * t).im = t  := by simp
  have hbot : Tendsto (fun (_ : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + T * I)) atTop
      (𝓝 <| ∫ (x : ℝ) in σ..σ', f (x + T * I)) := by exact tendsto_const_nhds
  have hvert (s : ℝ) (int : Integrable (fun (y : ℝ) ↦ f (s + y * I))) :
      Tendsto (fun (U : ℝ) ↦ I * ∫ (y : ℝ) in T..U, f (s + y * I)) atTop
        (𝓝 <| I * ∫ (y : ℝ) in Ioi T, f (s + y * I)) := by
    exact (intervalIntegral_tendsto_integral_Ioi T int.restrict tendsto_id).const_smul I
  have := ((hbot.sub htop).add (hvert σ' hright)).sub (hvert σ hleft)
  simpa only [RectangleIntegral, UpperUIntegral, h_re, h_im, sub_zero,
    ← integral_Ici_eq_integral_Ioi]

@[blueprint
  (title := "RectangleIntegral-tendsTo-LowerU")
  (statement := /--
  Let $\sigma,\sigma' \in \mathbb{R}$, and $f : \mathbb{C} \to \mathbb{C}$ such that
  the vertical integrals $\int_{(\sigma)}f(s)ds$ and $\int_{(\sigma')}f(s)ds$ exist and
  the horizontal integral $\int_{(\sigma)}^{\sigma'}f(x + yi)dx$ vanishes as $y \to -\infty$.
  Then the limit of rectangle integrals
  $$\int_{\sigma-iU}^{\sigma'-iT}f(s)ds$$
  as $U\to\infty$ is the ``LowerUIntegral'' of $f$.
  -/)
  (proof := /-- Almost by definition. -/)
  (proofUses := ["RectangleIntegral", "LowerUIntegral"])
  (latexEnv := "lemma")]
lemma RectangleIntegral_tendsTo_LowerU {σ σ' T : ℝ} {f : ℂ → ℂ}
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    Tendsto (fun (U : ℝ) ↦ RectangleIntegral f (σ - I * U) (σ' - I * T)) atTop
      (𝓝 (- LowerUIntegral f σ σ' T)) := by
  have h_re  (s : ℝ) (t : ℝ) : (s  - I * t).re = s  := by simp
  have h_im  (s : ℝ) (t : ℝ) : (s  - I * t).im = -t  := by simp
  have hbot' :
      Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x - y * I)) atTop (𝓝 0) := by
    convert (hbot.comp tendsto_neg_atTop_atBot) using 1
    ext; simp only [Function.comp_apply, ofReal_neg, neg_mul]; rfl
  have htop : Tendsto (fun (_ : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x - T * I)) atTop
      (𝓝 <| ∫ (x : ℝ) in σ..σ', f (x - T * I)) := tendsto_const_nhds
  have hvert (s : ℝ) (int : Integrable (fun (y : ℝ) ↦ f (s + y * I))) :
      Tendsto (fun (U : ℝ) ↦ I * ∫ (y : ℝ) in -U..-T, f (s + y * I)) atTop
        (𝓝 <| I * ∫ (y : ℝ) in Iic (-T), f (s + y * I)) := by
    have := (intervalIntegral_tendsto_integral_Iic (-T) int.restrict tendsto_id).const_smul I
    convert! (this.comp tendsto_neg_atTop_atBot) using 1
  have := ((hbot'.sub htop).add (hvert σ' hright)).sub (hvert σ hleft)
  rw [zero_sub] at this
  simp_rw [RectangleIntegral, LowerUIntegral, HIntegral, VIntegral, h_re, h_im, ofReal_neg, neg_mul,
    neg_add_rev, neg_sub]
  have final :
      (((-∫ (x : ℝ) in σ..σ', f (↑x - ↑T * I)) +
          I * ∫ (y : ℝ) in Iic (-T), f (↑σ' + ↑y * I)) -
          I * ∫ (y : ℝ) in Iic (-T), f (↑σ + ↑y * I)) =
      (-(I * ∫ (y : ℝ) in Iic (-T), f (↑σ + ↑y * I)) +
        ((I * ∫ (y : ℝ) in Iic (-T), f (↑σ' + ↑y * I)) -
          ∫ (x : ℝ) in σ..σ', f (↑x - ↑T * I))) := by
    ring_nf
    congr
    ext
    ring_nf
  exact final ▸ this
