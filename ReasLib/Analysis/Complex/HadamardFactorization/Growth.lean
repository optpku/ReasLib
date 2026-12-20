/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.Analysis.Complex.HadamardFactorization.Product
public import ReasLib.Analysis.Complex.EntireOrder.Quotient
public import ReasLib.Analysis.Complex.HadamardFactorization.Summability
public import LeanCert.Analysis.HadamardSupport.Analysis.Complex.ExpPoly.Growth

/-!
# Hadamard factorization from a logarithmic growth bound

Write the function as a zero-free factor, a monomial and a normalized
canonical product. The inverse moments give an upper bound on the
canonical product. Jensen's formula and the Poisson kernel transfer the
growth bound to the zero-free factor, also on disks with boundary zeros.
-/

public section
noncomputable section

open Set
namespace Complex.Hadamard

/-- The quotient by the prescribed divisor grows with any exponent
strictly between the input order and the next integer. -/
theorem hadamardQuotient_bound {m n : ℕ} {ρ τ : ℝ} {f H : ℂ → ℂ}
    (hρ : 0 ≤ ρ) (hm : m ≤ ρ) (ht : ρ < τ) (ht' : τ ≤ m + 1)
    (hf : Differentiable ℂ f)
    (hg : ∃ C > 0, ∀ z, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ)
    (hH : Differentiable ℂ H) (hne : ∀ z, H z ≠ 0)
    (hs : Summable fun p : divisorZeroIndex₀ f univ ↦ ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))
    (he : ∀ z, f z = H z * z ^ n * divisorCanonicalProduct m f univ z) :
    ∃ C > 0, ∀ z, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) := by
  have hs' := summable_norm_inv_rpow_divisorZeroIndex₀_of_growth hρ ht hf hg
  obtain ⟨B, hB, hb⟩ := exists_bound_divisorCanonicalProduct (hm.trans_lt ht) ht' hs hs'
  obtain ⟨A, hA, ha⟩ := hg
  refine ⟨3 * (A + B) * 3 ^ τ, by positivity,
    norm_le_exp_rpow_of_mul (hρ.trans ht.le) hA.le hB.le hH hne
      (differentiableAt_divisorCanonicalProduct_univ m f hs) (divisorCanonicalProduct_zero ..)
      (fun z hz ↦ ?_) hb⟩
  have h := he z
  rw [mul_right_comm] at h
  calc
    _ ≤ ‖f z‖ := by
      rw [h, norm_mul _ (z ^ n), norm_pow]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz)
    _ ≤ 1 + ‖f z‖ := le_add_of_nonneg_left zero_le_one
    _ ≤ _ := (Real.log_le_iff_le_exp (by positivity)).mp
      ((ha z).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) ht.le) hA.le))

/-- Factorization from a global logarithmic growth bound. -/
theorem hadamard_factorization_of_growth {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hentire : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    ∃ (P : Polynomial ℂ),
      P.degree ≤ Nat.floor ρ ∧
      ∀ z : ℂ,
        f z =
          Complex.exp (Polynomial.eval z P) *
            z ^ (analyticOrderNatAt f 0) *
            divisorCanonicalProduct (Nat.floor ρ) f (Set.univ : Set ℂ) z := by
  set m : ℕ := Nat.floor ρ
  have h_sum :
      Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
        ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
    simpa [m] using
      (summable_norm_inv_pow_divisorZeroIndex₀_of_growth (f := f) (ρ := ρ)
        hρ hentire hgrowth)
  rcases exists_entire_nonzero_hadamardQuotient (m := m) (f := f) hentire hnot h_sum with
    ⟨H, hH_entire, hH_ne, hfactor⟩
  rcases Real.exists_between_self_and_floor_add_one_same_floor hρ with
    ⟨τ, hτ, hτ_lt, hτ_nonneg, hfloorτ'⟩
  have hfloorτ : Nat.floor τ = m := by
    simpa [m] using hfloorτ'
  have hτ_lt_m : τ < (m + 1 : ℝ) := by
    simpa [m] using hτ_lt
  have hτ_lt_nat : τ < ((m + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using hτ_lt_m
  have hmρ : (m : ℝ) ≤ ρ := by
    have := Nat.floor_le hρ
    simpa [m] using this
  have hH_bound_rpow :
      ∃ C > 0, ∀ z : ℂ, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) :=
    hadamardQuotient_bound hρ hmρ hτ hτ_lt.le hentire hgrowth
      hH_entire hH_ne h_sum hfactor
  have hH_growth_nat :
      ∃ C > 0, ∀ z : ℂ, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (m + 1)) := by
    exact Real.exists_norm_le_exp_mul_pow_of_rpow_bound
      (f := H) (r := fun z : ℂ => 1 + ‖z‖)
      (fun z => by linarith [norm_nonneg z]) hτ_lt_nat hH_bound_rpow
  rcases zero_free_polynomial_growth_is_exp_poly (H := H) (n := m + 1)
      hH_entire hH_ne hH_growth_nat with
    ⟨P, hPn, hHP⟩
  have hPnat : P.natDegree ≤ m := by
    have hbound :
        ∃ C > 0, ∀ z : ℂ,
          ‖Complex.exp (Polynomial.eval z P)‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) := by
      rcases hH_bound_rpow with ⟨C, hCpos, hC⟩
      exact ⟨C, hCpos, fun z => by simpa [hHP z] using (hC z)⟩
    have := natDegree_le_floor_of_exp_eval_norm_bound hτ_nonneg P hbound
    simpa [hfloorτ] using this
  refine ⟨P, ?_, ?_⟩
  · have : P.degree ≤ m := Polynomial.degree_le_of_natDegree_le hPnat
    simpa [m] using this
  · intro z
    have hH' : H z = Complex.exp (Polynomial.eval z P) := by simpa using (hHP z)
    simpa [hH', mul_assoc, mul_left_comm, mul_comm, m] using (hfactor z)

end Complex.Hadamard
