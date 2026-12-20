/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.LaplaceTransform.Contour
import ReasLib.Analysis.Complex.RectangularContour.ArgumentPrinciple
import ReasLib.NumberTheory.LSeries.ExplicitFormula.PrimeTerms
import ReasLib.NumberTheory.LSeries.ZetaZeroCounting

/-!
# Finite-height explicit formula

The only pole of ζ in the rectangle is at one. The bound a < 2 excludes
the first trivial zero. Any analytic weight is allowed and may vanish at
zeros of ζ. The Laplace version uses the same vertical pairing as the
three terms of the prime expansion.
-/

noncomputable section

open Complex Filter Set Topology LaplaceTransform

namespace riemannZeta

variable {a b T : ℝ}

theorem finite_critical_rectangle (T : ℝ) :
    (zeroes_rect (Ioo 0 1) (Ioo (-T) T)).Finite := by
  refine ((finite_height T).image Subtype.val).subset ?_
  rintro p ⟨hp, ht, hz⟩
  exact ⟨⟨p, riemannXi_eq_zero_iff.mpr ⟨hp, hz⟩⟩, (abs_lt.mpr ht).le, rfl⟩

/-- Weighted argument principle in a rectangle that crosses the critical strip. -/
theorem rectangle_neg_logDeriv_mul {g : ℂ → ℂ}
    (ha : 0 < a) (ha' : a < 2) (hT : 0 < T)
    (ht : ∀ ρ : NontrivialZero, |(ρ : ℂ).im| ≠ T)
    (hg : AnalyticOnNhd ℂ g (Rectangle ((-a : ℝ) - T * I) ((1 + a : ℝ) + T * I))) :
    RectangleIntegral' (fun s ↦ -logDeriv riemannZeta s * g s)
      ((-a : ℝ) - T * I) ((1 + a : ℝ) + T * I) =
      g 1 - zeroes_sum (Ioo 0 1) (Ioo (-T) T) g := by
  classical
  let z : ℂ := ((-a : ℝ) : ℂ) - T * I
  let w : ℂ := ((1 + a : ℝ) : ℂ) + T * I
  have hre : z.re ≤ w.re := by simp [z, w]; linarith
  have him : z.im ≤ w.im := by simpa [z, w] using neg_le_self hT.le
  have hfin := finite_critical_rectangle T
  let S := insert (1 : ℂ) hfin.toFinset
  have h1 : (1 : ℂ) ∉ hfin.toFinset := by
    rw [hfin.mem_toFinset]
    exact fun h ↦ (lt_irrefl (1 : ℝ)) h.1.2
  have hi (p : ℂ) (hp : p ∈ S) : Rectangle z w ∈ 𝓝 p := by
    rw [rectangle_mem_nhds_iff, uIoo_of_le hre, uIoo_of_le him, mem_reProdIm]
    rw [show z.re = -a by simp [z], show z.im = -T by simp [z],
      show w.re = 1 + a by simp [w], show w.im = T by simp [w]]
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simp [ha, hT]; linarith
    obtain ⟨⟨h₁, h₂⟩, ht', _⟩ := hfin.mem_toFinset.mp hp
    exact ⟨⟨by linarith, by linarith⟩, ht'⟩
  have ho (p : ℂ) (hp : p ∈ Rectangle z w) (hn : p ∉ S) :
      (meromorphicOrderAt riemannZeta p).untop₀ = 0 := by
    have hp1 : p ≠ 1 := fun e ↦ hn (Finset.mem_insert.mpr (.inl e))
    have hz : riemannZeta p ≠ 0 := by
      intro h
      obtain ⟨hl, _, hd, hu⟩ := (mem_Rect hre him p).mp hp
      simp [z, w] at hl hd hu
      have hs : p.re ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_not_ge fun hp₀ ↦ ?_, re_lt_one_of_zero h⟩
        exact ne_zero_of_neg_two_lt_re_of_re_nonpos (by linarith) hp₀ h
      have him' := (abs_le.mpr ⟨hd, hu⟩).lt_of_ne (ht ⟨p, riemannXi_eq_zero_iff.mpr ⟨hs, h⟩⟩)
      exact hn (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr ⟨hs, abs_lt.mp him', h⟩))
    have hu := analyticOn_riemannZeta p hp1
    rw [hu.meromorphicOrderAt_eq, hu.analyticOrderAt_eq_zero.mpr hz]
    simp
  have hh := rectangleIntegral'_logDeriv_mul hre him (f := riemannZeta) (fun p _ ↦ meromorphic p)
    (g := fun s ↦ -g s) (fun s hs ↦ (hg s hs).neg) S hi ho
  rw [show (fun s ↦ -logDeriv riemannZeta s * g s) = fun s ↦ logDeriv riemannZeta s * -g s by
    ext; ring, hh, zeroes_sum_eq_toFinset_sum g hfin]
  unfold S
  rw [Finset.sum_insert h1, meromorphicOrderAt_one]
  change _ + (∑ p ∈ hfin.toFinset, (order p : ℂ) * -g p) = _
  simp only [mul_neg, Finset.sum_neg_distrib]
  simp [mul_comm, sub_eq_add_neg]

variable {φ : ℝ → ℂ}

/-- The integral along a horizontal edge has the same orientation at both heights. -/
def horizontalTerm (φ : ℝ → ℂ) (a T : ℝ) : ℂ :=
  HIntegral' (fun s ↦ -logDeriv riemannZeta s * bilateral φ (-s)) (-a) (1 + a) T

@[blueprint "kadiri-thm-3-1-q1-eq-12" (title := "Explicit formula at finite height")]
theorem explicitFormula_truncated (h : ExplicitTest φ b) (ha : 0 < a) (ha' : a < 2)
    (hab : a < b) (hT : 0 < T) (ht : ∀ ρ : NontrivialZero, |(ρ : ℂ).im| ≠ T) :
    primeIntegral φ a T - pairing (fun s ↦ -logDeriv riemannZeta s) φ (-a) T -
        horizontalTerm φ a T + horizontalTerm φ a (-T) =
      bilateral φ (-1) - zeroes_sum (Ioo 0 1) (Ioo (-T) T) (fun s ↦ bilateral φ (-s)) := by
  have hg : AnalyticOnNhd ℂ (fun s ↦ bilateral φ (-s))
      (Rectangle ((-a : ℝ) - T * I) ((1 + a : ℝ) + T * I)) := by
    intro s hs
    obtain ⟨hl, hu, _⟩ := (mem_Rect (by simp; linarith)
      (by simp; linarith) s).mp hs
    simp at hl hu
    exact h.analyticAt_neg ⟨by linarith, by linarith⟩
  have he := rectangle_neg_logDeriv_mul ha ha' hT ht hg
  rw [RectangleIntegral'_eq_edges, VIntegral'_eq_integral_Ioo _ _ (by linarith),
    VIntegral'_eq_integral_Ioo _ _ (by linarith)] at he
  exact he

end riemannZeta
