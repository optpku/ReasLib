/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.ArithmeticFunction.DivisorFunction
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Euler factors of Dirichlet series

At a prime, Dirichlet convolution becomes the Cauchy product of the two
series on prime powers. Multiplicative coefficients then give a convergent
Euler product. For completely multiplicative functions each factor is geometric.
-/

@[expose] public section

open Nat Finset ArithmeticFunction
open scoped LSeries.notation

namespace ArithmeticFunction

/-- The complex power on positive integers, extended by zero. -/
noncomputable def powR (ν : ℂ) : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun n ↦ (n : ℂ) ^ ν)

theorem powR_apply {n : ℕ} (hn : n ≠ 0) (ν : ℂ) : powR ν n = (n : ℂ) ^ ν := by
  simp [powR, toArithmeticFunction, hn]

theorem isMultiplicative_powR {ν : ℂ} : IsMultiplicative (powR ν) :=
  isMultiplicative_id.map
    (⟨⟨fun n ↦ (n : ℂ) ^ ν, by simp⟩, fun m n ↦ by
      dsimp; rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]⟩ : ℕ →* ℂ)
    (fun _ hn ↦ powR_apply hn _)

end ArithmeticFunction

namespace LSeries

/-- The sum over powers of a single prime, starting with the coefficient at one. -/
noncomputable def eulerFactor (f : ℕ → ℂ) (s : ℂ) (p : Nat.Primes) : ℂ :=
  ∑' k : ℕ, term f s (p.val ^ k)

variable {f g : ℕ → ℂ} {s : ℂ}

theorem eulerFactor_congr (h : ∀ {n}, n ≠ 0 → f n = g n) (s : ℂ) (p : Nat.Primes) :
    eulerFactor f s p = eulerFactor g s p :=
  tsum_congr fun _ ↦ term_congr h s _

theorem convolution_one (f : ℕ → ℂ) :
    f ⍟ 1 = (fun n ↦ ∑ d ∈ n.divisors, f d) := by
  funext n
  rw [convolution_def]
  simp only [Pi.one_apply, mul_one, Nat.sum_divisorsAntidiagonal (fun d _ ↦ f d)]

/-- A factor of a Dirichlet convolution is the product of the local factors. -/
theorem eulerFactor_convolution (hf : LSeriesSummable f s) (hg : LSeriesSummable g s)
    (p : Nat.Primes) :
    eulerFactor (f ⍟ g) s p = eulerFactor f s p * eulerFactor g s p := by
  have inj := Nat.pow_right_injective p.prop.one_lt
  unfold eulerFactor
  refine Eq.trans ?_ (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (hf.comp_injective inj).norm (hg.comp_injective inj).norm).symm
  refine tsum_congr fun k ↦ ?_
  simp only [Function.comp_apply]
  rw [term_of_ne_zero (pow_ne_zero k p.prop.ne_zero)]
  simp only [convolution_def]
  rw [Nat.sum_divisorsAntidiagonal_prime_pow (f := fun i ↦ f i.1 * g i.2) p.prop,
    Finset.sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [term_of_ne_zero (pow_ne_zero i p.prop.ne_zero),
    term_of_ne_zero (pow_ne_zero (k - i) p.prop.ne_zero), ← mul_div_mul_comm,
    ← Complex.natCast_mul_natCast_cpow, ← Nat.cast_mul, ← pow_add,
    Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))]

/-- Encode the summand as a pointwise product of arithmetic functions. -/
theorem term_eq_pmul (f : ℕ → ℂ) (s : ℂ) :
    term f s = ⇑((toArithmeticFunction f).pmul (powR (-s))) := by
  funext n
  by_cases hn : n = 0
  · simp [hn]
  change term f s n = (if n = 0 then 0 else f n) * powR (-s) n
  rw [term_of_ne_zero hn, powR_apply hn, ite_eq_right hn, Complex.cpow_neg, div_eq_mul_inv]

end LSeries

namespace LSeriesHasSum

variable {s a : ℂ}

/-- The Euler product for any multiplicative sequence of coefficients.
The value of the sequence at zero makes no contribution. -/
theorem eulerProduct {f : ℕ → ℂ} (h : LSeriesHasSum f s a)
    (hf : (toArithmeticFunction f).IsMultiplicative) :
    HasProd (LSeries.eulerFactor f s) a := by
  rw [LSeriesHasSum, LSeries.term_eq_pmul] at h
  rw [← h.tsum_eq]
  refine ((hf.pmul isMultiplicative_powR).eulerProduct_hasProd h.summable.norm).congr_fun ?_
  intro p
  unfold LSeries.eulerFactor
  rw [LSeries.term_eq_pmul]

/-- Combine complete multiplicativity with Mathlib's zeta summand homomorphism. -/
theorem eulerProduct_complete {f : ArithmeticFunction ℂ}
    (h : LSeriesHasSum f s a) (hf : ∃ F : ℕ →*₀ ℂ, F.toZeroHom = f) (hs : s ≠ 0) :
    HasProd (fun p : Nat.Primes ↦ (1 - f p * (p : ℂ) ^ (-s))⁻¹) a := by
  obtain ⟨F, rfl⟩ := hf
  have he : LSeries.term (F.toZeroHom : ArithmeticFunction ℂ) s = ⇑(F * riemannZetaSummandHom hs) := by
    funext n
    change LSeries.term _ s n = F n * (n : ℂ) ^ (-s)
    rw [LSeries.term_of_ne_zero' hs, Complex.cpow_neg, div_eq_mul_inv]
    rfl
  have hsum : HasSum (⇑(F * riemannZetaSummandHom hs)) a :=
    HasSum.congr_fun h (fun n ↦ (congrFun he n).symm)
  rw [← hsum.tsum_eq]
  have ep := EulerProduct.eulerProduct_completely_multiplicative_hasProd
    (f := F * riemannZetaSummandHom hs) hsum.summable.norm
  exact ep.congr_fun fun _ ↦ rfl

end LSeriesHasSum
