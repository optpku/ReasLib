/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.LaplaceTransform.PartialFractions
import ReasLib.NumberTheory.LSeries.ExplicitFormula.PrimeTerms
import ReasLib.NumberTheory.LSeries.ZetaZeroSums

/-!
# The sum over the zeros of ξ

The canonical product provides its partial fractions on each exterior
line. A single shift for the general partial-fraction series gives absolute
summability and the limit, without selecting ordinates between the zeros.
-/

noncomputable section

open Complex Filter Topology Set LaplaceTransform

namespace riemannZeta

variable {φ : ℝ → ℂ} {a b : ℝ}

def zeroWeight (φ : ℝ → ℂ) (ρ : NontrivialZero) : ℂ :=
  (order ρ : ℂ) * bilateral φ (-ρ)

/-- Logarithmic derivative of ξ with the constant term at zero removed. -/
def xiMultiplier (s : ℂ) := logDeriv riemannXi s + completedRiemannZeta₀ 0

theorem tendsto_xi_pairings (h : ExplicitTest φ b 2) (ha : 0 < a) (hab : a < b) :
    Summable (zeroWeight φ) ∧
    Tendsto (fun T ↦ pairing xiMultiplier φ (1+a) T - pairing xiMultiplier φ (-a) T)
      atTop (𝓝 (∑' ρ, zeroWeight φ ρ)) := by
  refine h.pairing_partialFractions (ι := NontrivialZero) (p := fun ρ : NontrivialZero ↦ (ρ : ℂ))
    (c := fun ρ : NontrivialZero ↦ (order ρ : ℂ)) (ε := a) (q := 3/2)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (fun ρ ↦ ne_zero_of_zero ρ.zero) (by constructor <;> norm_num) ?_ ha ?_ ?_
  · refine (summable_order_mul_norm_inv_rpow (p := 3/2) (by norm_num)).congr fun ρ ↦ ?_
    rw [norm_intCast, abs_of_pos (one_pos.trans_le ρ.one_le_order)]
  · intro ρ
    exact ⟨by linarith [ρ.strip.1], by linarith [ρ.strip.2]⟩
  · intro s hs
    refine hasSum_riemannXi (s := s) fun he ↦ ?_
    have hr := (riemannXi_eq_zero_iff.mp he).1
    rcases hs with h | h <;> linarith [hr.1, hr.2]

theorem summable_zeroWeight (h : ExplicitTest φ b 2) (hb : 0 < b) :
    Summable (zeroWeight φ) :=
  (tendsto_xi_pairings h (half_pos hb) (half_lt_self hb)).1

end riemannZeta
