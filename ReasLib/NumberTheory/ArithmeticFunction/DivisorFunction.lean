/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.ArithmeticFunction.PowerDivisors
public import ReasLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Divisor functions and squarefree divisors

Divisor summation carries the squarefree indicator to `2 ^ ω n`, then to
`σ 0 (n ^ 2)`, then to `σ 0 n ^ 2`. This gives the corresponding majorants
by successive powers of Dirichlet convolution with the constant-one function.
-/

@[expose] public section

open Nat Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.sigma
  ArithmeticFunction.Moebius ArithmeticFunction.omega

theorem Nat.sum_divisorsAntidiagonal_prime_pow {A : Type*} [AddCommMonoid A]
    {k p : ℕ} {f : ℕ × ℕ → A} (hp : Nat.Prime p) :
    ∑ x ∈ (p ^ k).divisorsAntidiagonal, f x =
      ∑ i ∈ range (k + 1), f (p ^ i, p ^ (k - i)) := by
  rw [sum_divisorsAntidiagonal (fun a b ↦ f (a,b)), sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (mem_range.mp hi)) hp.pos]

namespace ArithmeticFunction

variable {R : Type*}

def IsAdditive [AddZeroClass R] (f : ArithmeticFunction R) : Prop :=
  ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → Coprime m n → f (m * n) = f m + f n

def IsCompletelyAdditive [AddZeroClass R] (f : ArithmeticFunction R) : Prop :=
  ∀ {m n}, m ≠ 0 → n ≠ 0 → f (m * n) = f m + f n

lemma IsCompletelyAdditive.isAdditive [AddZeroClass R] {f : ArithmeticFunction R}
    (hf : IsCompletelyAdditive f) : IsAdditive f :=
  fun hm hn _ ↦ hf hm hn

theorem isAdditive_cardDistinctFactors : IsAdditive ω :=
  fun _ _ h ↦ cardDistinctFactors_mul h

theorem isCompletelyAdditive_cardFactors : IsCompletelyAdditive cardFactors :=
  fun hm hn ↦ cardFactors_mul hm hn

/-- Exponentiating an additive arithmetic function gives a multiplicative
function. The value at zero is set by the arithmetic function structure. -/
theorem IsAdditive.pow {A : Type*} [MonoidWithZero A] {f : ArithmeticFunction ℕ}
    (hf : f.IsAdditive) (k : A) {h : ArithmeticFunction A}
    (hh : ∀ n, n ≠ 0 → h n = k ^ f n) : h.IsMultiplicative := by
  have hone := hf one_ne_zero one_ne_zero (coprime_one_right 1)
  rw [mul_one, left_eq_add] at hone
  refine ⟨by rw [hh 1 one_ne_zero, hone, pow_zero], fun {m n} hmn ↦ ?_⟩
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [hh _ (mul_ne_zero hm hn), hh _ hm, hh _ hn, hf hm hn hmn, pow_add]

/-- The ordinary divisor function. -/
abbrev tau : ArithmeticFunction ℕ := σ 0

scoped notation "τ" => ArithmeticFunction.tau

/-- Composing with a multiplicative map which preserves coprimality. -/
theorem IsMultiplicative.comp {A : Type*} [MonoidWithZero A]
    {f h : ArithmeticFunction A} (hf : f.IsMultiplicative) (g : ℕ →* ℕ)
    (hg : ∀ {m n}, Coprime m n → Coprime (g m) (g n))
    (hh : ∀ n, h n = f (g n)) : h.IsMultiplicative := by
  refine ⟨by rw [hh, g.map_one, hf.map_one], fun {m n} hmn ↦ ?_⟩
  rw [hh, hh, hh, g.map_mul, hf.map_mul_of_coprime (hg hmn)]

/-- Postcomposing away from zero allows the map to send zero to a nonzero value. -/
theorem IsMultiplicative.map {A B : Type*} [MonoidWithZero A] [MonoidWithZero B]
    {f : ArithmeticFunction A} {h : ArithmeticFunction B} (hf : f.IsMultiplicative)
    (g : A →* B) (hh : ∀ n, n ≠ 0 → h n = g (f n)) : h.IsMultiplicative := by
  refine ⟨by rw [hh 1 one_ne_zero, hf.map_one, g.map_one], fun {m n} hmn ↦ ?_⟩
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [hh _ (mul_ne_zero hm hn), hh _ hm, hh _ hn, hf.map_mul_of_coprime hmn, g.map_mul]

/-- Number of ordered factorizations into `k` factors. -/
def divisorFunction (k : ℕ) : ArithmeticFunction ℕ := ζ ^ k

theorem isMultiplicative_divisorFunction (k : ℕ) : (divisorFunction k).IsMultiplicative :=
  isMultiplicative_zeta.pow

@[simp] theorem divisorFunction_two : divisorFunction 2 = σ 0 := by
  ext n
  rw [divisorFunction, sq, mul_zeta_apply, sigma_zero_apply]
  have hz (d : ℕ) (hd : d ∈ n.divisors) : ζ d = 1 :=
    zeta_apply_ne (Nat.ne_of_gt (pos_of_mem_divisors hd))
  rw [sum_congr rfl hz, sum_const, smul_eq_mul, mul_one]

theorem divisorFunction_succ_apply (k n : ℕ) :
    divisorFunction (k + 1) n = ∑ d ∈ n.divisors, divisorFunction k d := by
  rw [divisorFunction, pow_succ, mul_zeta_apply]; rfl

theorem divisorFunction_prime_pow {k : ℕ} (hk : 0 < k) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    divisorFunction k (p ^ a) = (a + k - 1).choose (k - 1) := by
  obtain ⟨k, rfl⟩ := exists_eq_succ_of_ne_zero hk.ne'
  induction k generalizing a with
  | zero => simp [divisorFunction, hp.ne_zero]
  | succ k ih =>
    rw [divisorFunction_succ_apply, sum_divisors_prime_pow hp]
    simp_rw [fun j ↦ ih j (succ_pos _)]
    simpa [add_assoc, add_left_comm, add_comm] using sum_range_add_choose a k

theorem divisorFunction_apply {k n : ℕ} (hk : 0 < k) (hn : n ≠ 0) :
    divisorFunction k n = ∏ p ∈ n.primeFactors, (n.factorization p + k - 1).choose (k - 1) := by
  rw [(isMultiplicative_divisorFunction k).multiplicative_factorization _ hn,
    prod_factorization_eq_prod_primeFactors]
  exact prod_congr rfl fun p hp ↦ divisorFunction_prime_pow hk (prime_of_mem_primeFactors hp) _

/-- The number of squarefree divisors of a nonzero integer. -/
theorem card_squarefree_divisors {n : ℕ} (hn : n ≠ 0) :
    #(n.divisors.filter Squarefree) = 2 ^ ω n := by
  have h := Nat.sum_divisors_filter_squarefree (f := fun _ ↦ (1 : ℕ)) hn
  rw [Nat.factors_eq] at h
  simpa using! h

theorem sum_moebius_sq {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, μ d ^ 2 = (2 : ℤ) ^ ω n := by
  simp_rw [moebius_sq]
  rw [← sum_filter, sum_const, card_squarefree_divisors hn]
  simp

theorem two_pow_omega_le_sigma_zero {n : ℕ} (hn : n ≠ 0) : 2 ^ ω n ≤ σ 0 n := by
  rw [sigma_zero_apply, ← card_squarefree_divisors hn]
  exact card_filter_le _ _

/-- Count divisors of the square of the argument. -/
def tauOnSquares : ArithmeticFunction ℕ := ⟨fun n ↦ σ 0 (n ^ 2), by simp⟩

theorem isMultiplicative_tauOnSquares : tauOnSquares.IsMultiplicative :=
  (isMultiplicative_sigma (k := 0)).comp (powMonoidHom 2)
    (fun hp ↦ (hp.pow_left 2).pow_right 2) (fun _ ↦ rfl)

theorem tauOnSquares_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    tauOnSquares (p ^ k) = 2 * k + 1 := by
  change σ 0 ((p ^ k) ^ 2) = _
  rw [← pow_mul, mul_comm k, sigma_zero_apply_prime_pow hp]

theorem sum_two_pow_omega (n : ℕ) :
    ∑ d ∈ n.divisors, 2 ^ ω d = σ 0 (n ^ 2) := by
  let f : ArithmeticFunction ℕ := ⟨fun d ↦ if d = 0 then 0 else 2 ^ ω d, rfl⟩
  have he (m : ℕ) (hm : m ≠ 0) : f m = 2 ^ ω m := ite_eq_right hm
  have h : f * ζ = tauOnSquares := by
    refine (IsMultiplicative.eq_iff_eq_on_prime_powers _
      ((isAdditive_cardDistinctFactors.pow 2 he).mul isMultiplicative_zeta)
      _ isMultiplicative_tauOnSquares).mpr ?_
    intro p k hp
    rw [mul_zeta_apply, sum_divisors_prime_pow hp, tauOnSquares_prime_pow hp]
    simp_rw [fun i ↦ he (p ^ i) (pow_ne_zero i hp.ne_zero)]
    rw [sum_range_succ']
    simp [cardDistinctFactors_apply_prime_pow hp (Nat.succ_ne_zero _)]
    omega
  change _ = tauOnSquares n
  rw [← h, mul_zeta_apply]
  exact sum_congr rfl fun d hd ↦ (he d (pos_of_mem_divisors hd).ne').symm

theorem sum_tauOnSquares (n : ℕ) :
    ∑ d ∈ n.divisors, σ 0 (d ^ 2) = σ 0 n ^ 2 := by
  have h : tauOnSquares * ζ = (σ 0).ppow 2 := by
    refine (IsMultiplicative.eq_iff_eq_on_prime_powers _
      (isMultiplicative_tauOnSquares.mul isMultiplicative_zeta) _
      isMultiplicative_sigma.ppow).mpr ?_
    intro p k hp
    rw [mul_zeta_apply, sum_divisors_prime_pow hp, ppow_apply (by decide),
      sigma_zero_apply_prime_pow hp]
    simp_rw [tauOnSquares_prime_pow hp]
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  rw [← ppow_apply (by decide : 0 < 2), ← h, mul_zeta_apply]; rfl

theorem tauOnSquares_le_divisorFunction_three (n : ℕ) :
    σ 0 (n ^ 2) ≤ divisorFunction 3 n := by
  rw [← sum_two_pow_omega, divisorFunction_succ_apply 2, divisorFunction_two]
  exact sum_le_sum fun d hd ↦ two_pow_omega_le_sigma_zero (pos_of_mem_divisors hd).ne'

theorem sigma_zero_sq_le_divisorFunction_four (n : ℕ) :
    σ 0 n ^ 2 ≤ divisorFunction 4 n := by
  rw [← sum_tauOnSquares, divisorFunction_succ_apply 3]
  exact sum_le_sum fun d _ ↦ tauOnSquares_le_divisorFunction_three d

lemma isCompletelyMultiplicative_liouville {A : Type*} [Ring A] :
    ∃ F : ℕ →*₀ A, F.toZeroHom = (liouville : ArithmeticFunction A) := by
  apply (exists_monoidWithZeroHom_iff _).mpr
  exact ⟨by simp [intCoe_apply, liouville_apply_one], fun m n ↦ by
    simp only [intCoe_apply, liouville_apply_mul, Int.cast_mul]⟩

lemma liouville_eq_moebius_on_squarefree (n : ℕ) (hn : Squarefree n) : liouville n = μ n := by
  have hn0 : n ≠ 0 := fun h => not_squarefree_zero (h ▸ hn)
  rw [liouville_apply hn0]
  rw [moebius_apply_of_squarefree hn,
    ← ((cardDistinctFactors_eq_cardFactors_iff_squarefree hn0).2 hn)]

section Ramanujan

variable {A : Type*} [CommSemiring A]

private def geom (a : A) (k : ℕ) := ∑ i ∈ range (k + 1), a ^ i

private theorem geom_mul_geom (a : A) (i j : ℕ) :
    geom a i * geom a j =
      ∑ l ∈ range (min i j + 1), a ^ l * geom a (i + j - l * 2) := by
  induction i generalizing j with
  | zero => simp [geom]
  | succ i ih =>
    cases j with
    | zero => simp [geom]
    | succ j =>
      have he : geom a (i + 1 + (j + 1)) = geom a i + a ^ (i + 1) * geom a (j + 1) := by
        unfold geom
        rw [show i + 1 + (j + 1) + 1 = i + 1 + (j + 1 + 1) by omega, sum_range_add, mul_sum]
        simp only [pow_add]
      have hi : geom a (i + 1) = geom a i + a ^ (i + 1) := sum_range_succ _ _
      have hj : geom a (j + 1) = a * geom a j + 1 := by
        unfold geom
        rw [sum_range_succ', mul_sum]
        rw [pow_zero]
        exact congrArg (· + 1) (sum_congr rfl fun i _ ↦ _root_.pow_succ' a i)
      rw [Nat.succ_min_succ, sum_range_succ', pow_zero, zero_mul, Nat.sub_zero, one_mul, he]
      have hr (l : ℕ) : i + 1 + (j + 1) - (l + 1) * 2 = i + j - l * 2 := by omega
      simp_rw [hr, pow_succ' a, mul_assoc, ← mul_sum, ← ih]
      rw [hi, hj]
      ring

private theorem geom_product_sum (a b : A) (k : ℕ) :
    (∑ i ∈ range (k + 1), (geom a i * b ^ i) * geom a (k - i)) =
      ∑ l ∈ range (k / 2 + 1), (a * b) ^ l * (geom a (k - l * 2) * geom b (k - l * 2)) := by
  have h (i : ℕ) (hi : i ∈ range (k + 1)) :
      (geom a i * b ^ i) * geom a (k - i) =
        ∑ l ∈ range (min i (k - i) + 1), (a ^ l * geom a (k - l * 2)) * b ^ i := by
    rw [mul_right_comm, geom_mul_geom, Nat.add_sub_of_le (le_of_lt_succ (mem_range.mp hi)), sum_mul]
  rw [sum_congr rfl h]
  conv_rhs =>
    arg 2
    ext l
    rw [show geom b (k - l * 2) = ∑ i ∈ range (k - l * 2 + 1), b ^ i from rfl, mul_sum, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ ↦ ⟨x.2, x.1 - x.2⟩) (fun x _ ↦ ⟨x.2 + x.1, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, l⟩ h
    simp only [mem_sigma, mem_range] at h ⊢
    omega
  · rintro ⟨l, i⟩ h
    simp only [mem_sigma, mem_range] at h ⊢
    omega
  · rintro ⟨i, l⟩ h
    simp only [mem_sigma, mem_range] at h
    simp [Nat.sub_add_cancel (show l ≤ i by omega)]
  · rintro ⟨l, i⟩ _
    simp
  · rintro ⟨i, l⟩ h
    simp only [mem_sigma, mem_range] at h
    dsimp only
    rw [mul_pow, mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (show l ≤ i by omega)]

/-- Ramanujan's product identity at the level of coefficients. For the two
power functions `f(n) = n^α` and `g(n) = n^β`, the two sums of divisors on
the right are `σ_α` and `σ_β`. -/
theorem divisorSum_product (f g : ℕ →*₀ A) :
    let F : ArithmeticFunction A := f.toZeroHom
    let G : ArithmeticFunction A := g.toZeroHom
    let H := (ζ : ArithmeticFunction A) * F
    (H.pmul G) * H =
      powDivisorConvolution 2 (F.pmul G) (H.pmul ((ζ : ArithmeticFunction A) * G)) := by
  intro F G H
  have hF : F.IsMultiplicative := f.isMultiplicative
  have hG : G.IsMultiplicative := g.isMultiplicative
  have hH : H.IsMultiplicative := isMultiplicative_zeta.natCast.mul hF
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ ((hH.pmul hG).mul hH)
    _ ((hF.pmul hG).powDivisorConvolution (hH.pmul (isMultiplicative_zeta.natCast.mul hG)) 2)).mpr ?_
  intro p k hp
  have e (h : ArithmeticFunction A) {c : A} (hc : ∀ j : ℕ, h (p ^ j) = c ^ j) (i : ℕ) :
      ((ζ : ArithmeticFunction A) * h) (p ^ i) = geom c i := by
    rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
    exact sum_congr rfl fun j _ ↦ hc j
  rw [mul_apply, Nat.sum_divisorsAntidiagonal_prime_pow hp, powDivisorConvolution_prime_pow hp (by decide)]
  have ef (i : ℕ) : F (p ^ i) = f p ^ i := map_pow f p i
  have eg (i : ℕ) : G (p ^ i) = g p ^ i := map_pow g p i
  have eh (i : ℕ) : H (p ^ i) = geom (f p) i := e F ef i
  have ej (i : ℕ) : ((ζ : ArithmeticFunction A) * G) (p ^ i) = geom (g p) i := e G eg i
  simp only [pmul_apply, eh, ef, eg, ej]
  simpa only [mul_pow] using geom_product_sum (f p) (g p) k

end Ramanujan

end ArithmeticFunction
