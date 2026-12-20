/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Inverse moments from weighted counting bounds

A polynomial growth estimate for the mass of finite balls implies
summability of higher inverse moments. Weights can encode multiplicities.
The points need not carry a topology and the radii need not be injective.
-/

public section

open Filter

/-- Dyadic estimate for a weighted P-series. The covering finsets may
contain extra points and the growth bound starts at radius one. -/
theorem Real.summable_mul_inv_rpow_of_sum_le {ι : Type*} {r w : ι → ℝ} {C ρ τ : ℝ}
    (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i) (hρ : 0 ≤ ρ) (ht : ρ < τ)
    (s : ℝ → Finset ι)
    (hs : ∀ R ≥ 1, ∀ i, w i ≠ 0 → 0 < r i → r i ≤ R → i ∈ s R)
    (hb : ∀ R ≥ 1, ∑ i ∈ s R, w i ≤ C * R ^ ρ) :
    Summable fun i ↦ w i * (r i)⁻¹ ^ τ := by
  classical
  let B (n : ℕ) := s (2 ^ (n + 1))
  let f := fun p : ℕ × ι ↦ if p.2 ∈ B p.1 then w p.2 * ((2 : ℝ) ^ (-τ)) ^ p.1 else 0
  have hn : 0 ≤ f := by
    intro p
    simp only [f, Pi.zero_apply]
    split
    · exact mul_nonneg (hw _) (by positivity)
    · exact le_rfl
  have he (n : ℕ) (i : ι) (hi : i ∉ B n) : f (n,i) = 0 := by simp [f, hi]
  have hf : Summable f := by
    refine (summable_prod_of_nonneg hn).mpr
      ⟨fun n ↦ summable_of_ne_finset_zero (he n), ?_⟩
    have hg := summable_geometric_of_lt_one (r := (2 : ℝ) ^ (ρ - τ))
      (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr ht))
    refine Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun i ↦ hn (n,i))
      (fun n ↦ ?_) (hg.mul_left (C * 2 ^ ρ))
    rw [tsum_eq_sum (he n)]
    calc
      _ = (∑ i ∈ B n, w i) * ((2 : ℝ) ^ (-τ)) ^ n := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi
      _ ≤ C * ((2 : ℝ) ^ (n + 1)) ^ ρ * ((2 : ℝ) ^ (-τ)) ^ n :=
        mul_le_mul_of_nonneg_right (hb _ (one_le_pow₀ one_le_two)) (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast_mul (by norm_num), Nat.cast_add, Nat.cast_one, add_mul, one_mul,
          Real.rpow_add (by norm_num), mul_comm (n : ℝ) ρ,
          Real.rpow_mul_natCast (by norm_num), sub_eq_add_neg,
          Real.rpow_add (by norm_num), mul_pow]
        ring
  have hflip := (Equiv.prodComm ι ℕ).summable_iff.mpr hf
  refine Summable.of_norm_bounded_eventually hflip.prod ?_
  have hevent : ∀ᶠ i in cofinite, i ∉ s 1 :=
    eventually_cofinite.mpr (by simp)
  filter_upwards [hevent] with i hi
  have ht' := hρ.trans_lt ht
  rw [Real.norm_of_nonneg (mul_nonneg (hw _) (Real.rpow_nonneg (inv_nonneg.mpr (hr _)) _))]
  have hsum : 0 ≤ ∑' n, f (n,i) := tsum_nonneg fun n ↦ hn (n,i)
  by_cases hw₀ : w i = 0
  · rw [hw₀, zero_mul]; exact hsum
  rcases (hr i).eq_or_lt with hi₀ | hi₀
  · rw [← hi₀, inv_zero, Real.zero_rpow ht'.ne', mul_zero]; exact hsum
  have hi₁ : 1 ≤ r i := le_of_not_gt fun h ↦ hi (hs 1 le_rfl i hw₀ hi₀ h.le)
  obtain ⟨n, hl, hu⟩ := exists_nat_pow_near hi₁ one_lt_two
  refine le_trans ?_ ((hflip.prod_factor i).le_tsum n fun m _ ↦ hn (m,i))
  change _ ≤ f (n,i)
  have hmem : i ∈ B n := hs _ (one_le_pow₀ one_le_two) i hw₀ hi₀ hu.le
  simp only [f, ite_eq_left hmem]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  rw [← Real.rpow_mul_natCast (by norm_num), mul_comm (-τ),
    Real.rpow_natCast_mul (by norm_num), Real.rpow_neg (by positivity),
    ← Real.inv_rpow (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (inv_anti₀ (by positivity) hl) ht'.le
