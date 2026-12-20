/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.Order

/-!
# Conjugation of complex derivatives and divisors

For a function commuting with complex conjugation, zeros and poles occur
with the same order at conjugate points. This also covers infinite order.
-/

public section

open Complex Filter Topology ComplexConjugate

variable {f : ℂ → ℂ} {z : ℂ}

theorem AnalyticAt.conj_conj (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (conj ∘ f ∘ conj) (conj z) := by
  rw [analyticAt_iff_eventually_differentiableAt] at hf ⊢
  have ht := continuous_conj.tendsto (conj z)
  rw [Complex.conj_conj] at ht
  exact (ht.eventually hf).mono fun _ h ↦ differentiableAt_conj_conj_iff.mpr h

namespace Complex

theorem deriv_conj_of_commute (h : ∀ w, f (conj w) = conj (f w)) (z : ℂ) :
    deriv f (conj z) = conj (deriv f z) := by
  have he : conj ∘ f ∘ conj = f := by ext1 w; simp [Function.comp, h]
  simpa only [he, Function.comp_apply, Complex.conj_conj] using
    congrFun (deriv_conj_conj (f := f)) (conj z)

theorem logDeriv_conj_of_commute (h : ∀ w, f (conj w) = conj (f w)) (z : ℂ) :
    logDeriv f (conj z) = conj (logDeriv f z) := by
  rw [logDeriv_apply, logDeriv_apply, deriv_conj_of_commute h, h, map_div₀]

theorem meromorphicOrderAt_conj_of_commute (hf : Meromorphic f)
    (h : ∀ w, f (conj w) = conj (f w)) (z : ℂ) :
    meromorphicOrderAt f (conj z) = meromorphicOrderAt f z := by
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝[≠] (conj z)) (𝓝[≠] z) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc := continuous_conj.tendsto (conj z)
      rw [Complex.conj_conj] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw he
      exact hw (by simpa using congrArg (conj : ℂ → ℂ) (show conj w = z from he))
  cases he : meromorphicOrderAt f z with
  | top =>
    rw [meromorphicOrderAt_eq_top_iff] at he ⊢
    filter_upwards [ht.eventually he] with w hw
    simpa only [h, map_eq_zero] using hw
  | coe n =>
    obtain ⟨g, hg, hg₀, hfg⟩ := (meromorphicOrderAt_eq_int_iff (hf z)).mp he
    refine (meromorphicOrderAt_eq_int_iff (hf _)).mpr
      ⟨_, hg.conj_conj, by simpa, ?_⟩
    filter_upwards [ht.eventually hfg] with w hw
    simpa only [Function.comp_apply, smul_eq_mul, h, map_mul, map_zpow₀, map_sub,
      Complex.conj_conj] using congrArg (conj : ℂ → ℂ) hw

end Complex
