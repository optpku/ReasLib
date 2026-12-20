/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Complex.RectangularContour.Residue
import Mathlib.Analysis.Meromorphic.Divisor

/-!
# The weighted argument principle

A single formula counts zeros positively and poles negatively. The weight
can vanish at a point of the divisor. The divisor of a locally zero germ
vanishes and its logarithmic derivative is zero on a punctured neighbourhood.
-/

open Complex Set Filter Topology

variable {f g : ℂ → ℂ} {z w p : ℂ}

private theorem order_logDeriv_nonneg_of_untop_eq_zero (hf : MeromorphicAt f p)
    (ho : (meromorphicOrderAt f p).untop₀ = 0) :
    0 ≤ meromorphicOrderAt (logDeriv f) p := by
  rcases eq_or_ne (meromorphicOrderAt f p) ⊤ with h | h
  · have he : f =ᶠ[𝓝[≠] p] (fun _ ↦ 0) := meromorphicOrderAt_eq_top_iff.mp h
    rw [meromorphicOrderAt_congr (logDeriv_congr_nhdsNE he)]
    simp
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
  rw [← hn] at ho
  exact meromorphicOrderAt_logDeriv_nonneg hf (by simpa [← hn] using ho)

theorem MeromorphicAt.residue_logDeriv_mul_eq_order (hf : MeromorphicAt f p) (hg : AnalyticAt ℂ g p) :
    residue (fun s ↦ _root_.logDeriv f s * g s) p = ((meromorphicOrderAt f p).untop₀ : ℂ) * g p := by
  rcases eq_or_ne (meromorphicOrderAt f p) ⊤ with h | h
  · have hz := order_logDeriv_nonneg_of_untop_eq_zero hf (by simp [h])
    change residue (_root_.logDeriv f * g) p = _
    rw [h, (hf.logDeriv.mul hg.meromorphicAt).residue_eq_zero]
    · simp
    rw [meromorphicOrderAt_mul hf.logDeriv hg.meromorphicAt]
    exact add_nonneg hz hg.meromorphicOrderAt_nonneg
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
  rw [hf.residue_logDeriv_mul hn.symm hg, ← hn]
  simp

/-- A finite set containing the divisor suffices, even when some of its
points are regular for the weighted logarithmic derivative. -/
theorem rectangleIntegral'_logDeriv_mul
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hf : MeromorphicOn f (Rectangle z w)) (hg : AnalyticOnNhd ℂ g (Rectangle z w))
    (S : Finset ℂ) (hint : ∀ p ∈ S, Rectangle z w ∈ 𝓝 p)
    (hreg : ∀ p ∈ Rectangle z w, p ∉ S → (meromorphicOrderAt f p).untop₀ = 0) :
    RectangleIntegral' (fun s ↦ logDeriv f s * g s) z w =
      ∑ p ∈ S, ((meromorphicOrderAt f p).untop₀ : ℂ) * g p := by
  have hm : MeromorphicOn (fun s ↦ logDeriv f s * g s) (Rectangle z w) :=
    hf.logDeriv.mul hg.meromorphicOn
  rw [rectangleIntegral'_eq_sum_of_order_nonneg_off_finset hre him hm S hint]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hR := mem_of_mem_nhds (hint p hp)
    exact (hf p hR).residue_logDeriv_mul_eq_order (hg p hR)
  intro p hp hn
  change 0 ≤ meromorphicOrderAt (logDeriv f * g) p
  rw [meromorphicOrderAt_mul (hf p hp).logDeriv (hg p hp).meromorphicAt]
  exact add_nonneg (order_logDeriv_nonneg_of_untop_eq_zero (hf p hp) (hreg p hp hn))
    (hg p hp).meromorphicOrderAt_nonneg

theorem divisor_support_rectangle_finite (f : ℂ → ℂ) (z w : ℂ) :
    (MeromorphicOn.divisor f (Rectangle z w)).support.Finite :=
  (MeromorphicOn.divisor f (Rectangle z w)).finiteSupport
    (IsCompact.reProdIm isCompact_uIcc isCompact_uIcc)

theorem rectangleIntegral_logDeriv_eq_sum_meromorphicOrderAt
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im) (hf : MeromorphicOn f (Rectangle z w))
    (hb : Disjoint (RectangleBorder z w) (MeromorphicOn.divisor f (Rectangle z w)).support) :
    RectangleIntegral' (logDeriv f) z w =
      ∑ p ∈ (divisor_support_rectangle_finite f z w).toFinset,
        ((MeromorphicOn.divisor f (Rectangle z w) p : ℤ) : ℂ) := by
  let S := (divisor_support_rectangle_finite f z w).toFinset
  have hi (p) (hp : p ∈ S) : Rectangle z w ∈ 𝓝 p := by
    have hs := (divisor_support_rectangle_finite f z w).mem_toFinset.mp hp
    exact rectangle_mem_nhds_of_interior hre him
      ((MeromorphicOn.divisor f (Rectangle z w)).supportWithinDomain hs) (Set.disjoint_right.mp hb hs)
  have ho (p) (hp : p ∈ Rectangle z w) (hn : p ∉ S) : (meromorphicOrderAt f p).untop₀ = 0 := by
    by_contra h
    apply hn
    apply (divisor_support_rectangle_finite f z w).mem_toFinset.mpr
    rwa [Function.mem_support, MeromorphicOn.divisor_apply hf hp]
  have h := rectangleIntegral'_logDeriv_mul hre him hf (g := fun _ ↦ 1)
    (fun _ _ ↦ analyticAt_const) S hi ho
  simp only [mul_one] at h
  rw [h]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [MeromorphicOn.divisor_apply hf (mem_of_mem_nhds (hi p hp))]

theorem rectangle_argumentChange_eq_two_pi_sum_meromorphicOrderAt
    {f : ℂ → ℂ} {z w : ℂ} {argumentChange : ℝ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (hf : MeromorphicOn f (Rectangle z w))
    (hno_boundary :
      Disjoint (RectangleBorder z w) (MeromorphicOn.divisor f (Rectangle z w)).support)
    (hargumentChange :
      (argumentChange : ℂ) =
        (2 * Real.pi : ℂ) * RectangleIntegral' (logDeriv f) z w) :
    argumentChange =
      2 * Real.pi *
        ∑ p ∈ (divisor_support_rectangle_finite f z w).toFinset,
          (((MeromorphicOn.divisor f (Rectangle z w)) p : ℤ) : ℝ) := by
  classical
  have hcomplex :
      (argumentChange : ℂ) =
        (2 * Real.pi : ℂ) *
          ∑ p ∈ (divisor_support_rectangle_finite f z w).toFinset,
            (((MeromorphicOn.divisor f (Rectangle z w)) p : ℤ) : ℂ) := by
    rw [hargumentChange]
    rw [rectangleIntegral_logDeriv_eq_sum_meromorphicOrderAt zRe_le_wRe zIm_le_wIm
      hf hno_boundary]
  have hre := congrArg Complex.re hcomplex
  simpa [Finset.mul_sum, mul_assoc] using hre
