/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville

/-!
# Convolution over power divisors

The two choices of placement of the Möbius weight in a sum over square
divisors give the squarefree indicator and the Liouville function.
-/

@[expose] public section

open Nat Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Unique splitting of a divisor, also when a coprime factor is zero. -/
theorem Nat.Coprime.unique_divisor_decomposition {a b d : ℕ} (hab : Coprime a b) (hd : d ∣ a * b) :
    ∃! p : ℕ × ℕ, p.1 ∣ a ∧ p.2 ∣ b ∧ p.1 * p.2 = d := by
  refine ⟨(d.gcd a, d.gcd b), ⟨d.gcd_dvd_right a, d.gcd_dvd_right b,
    (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).2 hd⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
  apply Prod.ext
  · change x = d.gcd a
    rw [← hxy, mul_comm x y]
    exact (Nat.gcd_mul_of_coprime_of_dvd (hab.symm.coprime_dvd_left hy) hx).symm
  · change y = d.gcd b
    rw [← hxy]
    exact (Nat.gcd_mul_of_coprime_of_dvd (hab.coprime_dvd_left hx) hy).symm

/-- For a divisor of each of two coprime factors, test divisibility of powers separately. -/
theorem Nat.Coprime.pow_dvd_mul_iff {m n a b k : ℕ} (hmn : m.Coprime n)
    (ha : a ∣ m) (hb : b ∣ n) : (a * b) ^ k ∣ m * n ↔ a ^ k ∣ m ∧ b ^ k ∣ n := by
  rw [mul_pow]
  exact ⟨fun hd ↦ ⟨((hmn.coprime_dvd_left ha).pow_left k).dvd_of_dvd_mul_right
    (dvd_of_mul_right_dvd hd), ((hmn.symm.coprime_dvd_left hb).pow_left k).dvd_of_dvd_mul_left
    (dvd_of_mul_left_dvd hd)⟩, fun hd ↦ Nat.mul_dvd_mul hd.1 hd.2⟩

theorem Nat.Coprime.pow_divisors_mul {m n k : ℕ} (hmn : m.Coprime n) :
    (m * n).divisors.filter (fun d ↦ d ^ k ∣ m * n) =
      ((m.divisors.filter fun a ↦ a ^ k ∣ m) ×ˢ
        (n.divisors.filter fun b ↦ b ^ k ∣ n)).image (fun p ↦ p.1 * p.2) := by
  rw [Nat.divisors_mul, Finset.mul_def, filter_image]
  congr 1
  ext ⟨a, b⟩
  simp only [mem_filter, mem_product]
  by_cases ha : a ∈ m.divisors <;> by_cases hb : b ∈ n.divisors <;> simp [ha, hb]
  exact hmn.pow_dvd_mul_iff (dvd_of_mem_divisors ha) (dvd_of_mem_divisors hb)

/-- Enumerate a convolution over power divisors by its ordered factorizations.
Restricting both coordinates to divisors also covers the degenerate case `k = 0`. -/
theorem Nat.sum_divisors_filter_pow_dvd {A : Type*} [AddCommMonoid A]
    (n k : ℕ) (f : ℕ → ℕ → A) :
    (∑ d ∈ n.divisors with d ^ k ∣ n, f d (n / d ^ k)) =
      ∑ p ∈ n.divisors ×ˢ n.divisors with p.1 ^ k * p.2 = n, f p.1 p.2 := by
  refine sum_bij' (fun d _ ↦ (d, n / d ^ k)) (fun p _ ↦ p.1)
    (fun d hd ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨hd, hdiv⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hd, mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd hdiv, (mem_divisors.mp hd).2⟩⟩, Nat.mul_div_cancel' hdiv⟩
  · obtain ⟨hp, he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_product.mp hp).1, ⟨p.2, he.symm⟩⟩
  · obtain ⟨hp, he⟩ := mem_filter.mp hp
    have h := Nat.pos_of_mem_divisors (mem_product.mp hp).1
    rw [← he, Nat.mul_div_cancel_left _ (pow_pos h _)]

namespace ArithmeticFunction

variable {R : Type*} [CommSemiring R] {f g : ArithmeticFunction R}

/-- Sum over divisors `d ∣ n` with `d ^ k ∣ n`. At `k = 1` this is Dirichlet convolution. -/
def powDivisorConvolution (k : ℕ) (f g : ArithmeticFunction R) : ArithmeticFunction R where
  toFun n := ∑ d ∈ n.divisors with d ^ k ∣ n, f d * g (n / d ^ k)
  map_zero' := by simp

theorem powDivisorConvolution_apply (k n : ℕ) :
    powDivisorConvolution k f g n = ∑ d ∈ n.divisors with d ^ k ∣ n, f d * g (n / d ^ k) :=
  rfl

@[simp] theorem powDivisorConvolution_one : powDivisorConvolution 1 f g = f * g := by
  ext n
  rw [powDivisorConvolution_apply, mul_apply, Nat.sum_divisorsAntidiagonal fun i j ↦ f i * g j]
  simp only [pow_one, filter_eq_self.mpr (fun _ h ↦ dvd_of_mem_divisors h)]

theorem IsMultiplicative.powDivisorConvolution (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) (k : ℕ) : (powDivisorConvolution k f g).IsMultiplicative := by
  refine ⟨by simp [powDivisorConvolution_apply, filter_singleton, hf.map_one, hg.map_one], ?_⟩
  intro m n hmn
  simp only [powDivisorConvolution_apply]
  rw [hmn.pow_divisors_mul, sum_image, sum_product, sum_mul_sum]
  · refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
    obtain ⟨ha, hak⟩ := mem_filter.mp ha
    obtain ⟨hb, hbk⟩ := mem_filter.mp hb
    rw [mul_pow, ← Nat.div_mul_div_comm hak hbk,
      hf.map_mul_of_coprime ((hmn.coprime_dvd_left (dvd_of_mem_divisors ha)).coprime_dvd_right
        (dvd_of_mem_divisors hb)),
      hg.map_mul_of_coprime ((hmn.coprime_dvd_left (div_dvd_of_dvd hak)).coprime_dvd_right
        (div_dvd_of_dvd hbk)), mul_mul_mul_comm]
  · refine hmn.mul_injOn_divisors.mono ?_
    exact Finset.coe_subset.mpr (Finset.product_subset_product
      (filter_subset _ _) (filter_subset _ _))

theorem powDivisorConvolution_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (r : ℕ) :
    powDivisorConvolution k f g (p ^ r) =
      ∑ i ∈ range (r / k + 1), f (p ^ i) * g (p ^ (r - i * k)) := by
  rw [powDivisorConvolution_apply, sum_filter, Nat.sum_divisors_prime_pow hp, ← sum_filter]
  have h : (range (r + 1)).filter (fun i ↦ (p ^ i) ^ k ∣ p ^ r) = range (r / k + 1) := by
    ext i
    simp only [mem_filter, mem_range, Nat.lt_succ_iff, ← pow_mul,
      Nat.pow_dvd_pow_iff_le_right hp.one_lt, ← Nat.le_div_iff_mul_le hk]
    exact and_iff_right_of_imp fun hi ↦ hi.trans (Nat.div_le_self _ _)
  rw [h]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← pow_mul, Nat.pow_div ((Nat.le_div_iff_mul_le hk).mp
    (Nat.lt_succ_iff.mp (mem_range.mp hi))) hp.pos]

theorem moebius_ppow_two_eq_powDivisorConvolution :
    moebius.ppow 2 = powDivisorConvolution 2 μ (ζ : ArithmeticFunction ℤ) := by
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ isMultiplicative_moebius.ppow _
    (isMultiplicative_moebius.powDivisorConvolution isMultiplicative_zeta.natCast 2)).mpr ?_
  intro p r hp
  rw [ppow_apply (by decide), powDivisorConvolution_prime_pow hp (by decide)]
  simp only [natCoe_apply, zeta_apply_ne (pow_ne_zero _ hp.ne_zero), Nat.cast_one, mul_one]
  match r with
  | 0 => simp
  | 1 => simp [moebius_apply_prime hp]
  | k + 2 =>
    rw [moebius_apply_prime_pow hp (by omega), Nat.add_div_right _ (by decide),
      sum_range_succ', sum_range_succ']
    have hz (i : ℕ) : μ (p ^ (i + 1 + 1)) = 0 := by
      rw [moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]
    simp [moebius_apply_prime hp, hz]

/-- The squarefree indicator weights the square divisor by its Möbius value. -/
theorem moebius_sq_eq (n : ℕ) : μ n ^ 2 = ∑ d ∈ n.divisors with d ^ 2 ∣ n, μ d := by
  rw [← ppow_apply (by decide : 0 < 2), moebius_ppow_two_eq_powDivisorConvolution,
    powDivisorConvolution_apply]
  refine sum_congr rfl fun d hd ↦ ?_
  obtain ⟨hd, h⟩ := mem_filter.mp hd
  have hn := Nat.pos_of_ne_zero (mem_divisors.mp hd).2
  have hne := (Nat.div_pos (Nat.le_of_dvd hn h) (pow_pos (pos_of_mem_divisors hd) _)).ne'
  simp [zeta_apply_ne hne]

theorem liouville_eq_powDivisorConvolution :
    liouville = powDivisorConvolution 2 (ζ : ArithmeticFunction ℤ) μ := by
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ isMultiplicative_liouville _
    (isMultiplicative_zeta.natCast.powDivisorConvolution isMultiplicative_moebius 2)).mpr ?_
  intro p r hp
  rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp,
    powDivisorConvolution_prime_pow hp (by decide), sum_range_succ]
  have hz : ∀ i ∈ range (r / 2), μ (p ^ (r - i * 2)) = 0 := by
    intro i hi
    have := mem_range.mp hi
    rw [moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]
  simp only [natCoe_apply, zeta_apply_ne (pow_ne_zero _ hp.ne_zero), Nat.cast_one,
    one_mul, sum_eq_zero hz, zero_add]
  rw [show r - r / 2 * 2 = r % 2 by omega, show (-1 : ℤ) ^ r = (-1) ^ (r % 2) by
    conv_lhs => rw [← Nat.mod_add_div r 2, pow_add, pow_mul]
    simp]
  rcases show r % 2 = 0 ∨ r % 2 = 1 by omega with h | h <;>
    simp [h, moebius_apply_prime hp]

/-- Placing the Möbius weight on the quotient instead gives the Liouville function. -/
theorem liouville_eq_sum_sq_dvd_moebius (n : ℕ) :
    liouville n = ∑ d ∈ n.divisors with d ^ 2 ∣ n, μ (n / d ^ 2) := by
  rw [liouville_eq_powDivisorConvolution,
    powDivisorConvolution_apply]
  refine sum_congr rfl fun d hd ↦ ?_
  simp [zeta_apply_ne (Nat.ne_of_gt (pos_of_mem_divisors (mem_filter.mp hd).1))]

end ArithmeticFunction

/-- Group pairs `(d, m)` with `d² m ≤ N` by their square divisor. -/
theorem Nat.sum_sq_divisors {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ → ℕ → A) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors with d ^ 2 ∣ n, f d (n / d ^ 2)) =
      ∑ d ∈ Icc 1 (Nat.sqrt N), ∑ m ∈ Icc 1 (N / d ^ 2), f d m := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ ↦ ⟨a.2, a.1 / a.2 ^ 2⟩) (fun a _ ↦ ⟨a.2 * a.1 ^ 2, a.1⟩)
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨n, d⟩ h
    simp only [mem_sigma, mem_Icc, mem_filter] at h
    obtain ⟨⟨hn, hnN⟩, hd, hd2⟩ := h
    have hp := pos_of_mem_divisors hd
    have hdn := Nat.le_of_dvd (show 0 < n from hn) hd2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp, Nat.le_sqrt.mpr
      (by simpa only [sq] using hdn.trans hnN)⟩,
      mem_Icc.mpr ⟨Nat.div_pos hdn (pow_pos hp _), Nat.div_le_div_right hnN⟩⟩
  · rintro ⟨d, m⟩ h
    simp only [mem_sigma, mem_Icc] at h
    have hd : 0 < d := h.1.1
    have hm : 0 < m := h.2.1
    have hd2 : d ^ 2 ∣ m * d ^ 2 := dvd_mul_left _ _
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm (pow_pos hd _),
      (Nat.le_div_iff_mul_le (pow_pos hd _)).mp h.2.2⟩, mem_filter.mpr ⟨mem_divisors.mpr
      ⟨Nat.dvd_of_pow_dvd (by decide) hd2, (Nat.mul_pos hm (pow_pos hd _)).ne'⟩, hd2⟩⟩
  · rintro ⟨n, d⟩ h
    have hd := (mem_filter.mp (mem_sigma.mp h).2).2
    dsimp at hd ⊢
    rw [Nat.div_mul_cancel hd]
  · rintro ⟨d, m⟩ h
    have hd : 0 < d := (mem_Icc.mp (mem_sigma.mp h).1).1
    dsimp
    rw [Nat.mul_div_cancel _ (pow_pos hd _)]
