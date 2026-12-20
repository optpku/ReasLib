/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import ReasLib.Analysis.PSeries.Shift

/-!
# Symmetric shifts of a convex summand

Group the right translate of each integer with the left translate of
the next one. Convexity bounds that pair by the unshifted endpoints.
Only the first left translate is unpaired.
-/

public section
open Set

theorem ConvexOn.add_sub_le_add {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioi 0) f)
    {x u : ℝ} (hx : 0 < x) (hu : u ∈ Icc (0 : ℝ) 1) :
    f (x + u) + f (x + 1 - u) ≤ f x + f (x + 1) := by
  have hy : x + 1 ∈ Ioi (0 : ℝ) := by exact mem_Ioi.mpr (by positivity)
  have h₁ := hf.2 hx hy (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  have h₂ := hf.2 hy hx (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  simp only [smul_eq_mul] at h₁ h₂
  rw [show (1 - u) * x + u * (x + 1) = x + u by ring] at h₁
  rw [show (1 - u) * (x + 1) + u * x = x + 1 - u by ring] at h₂
  linarith

/-- Symmetric shifts of a nonnegative convex series. -/
theorem ConvexOn.summable_shift_pair {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioi 0) f)
    (hn : ∀ x > 0, 0 ≤ f x) (hs : Summable fun n : ℕ ↦ f (n + 1))
    {θ : ℝ} (hθ : |θ| < 1) :
    Summable (fun n : ℕ ↦ f (n + 1 - θ) + f (n + 1 + θ)) ∧
    ∑' n : ℕ, (f (n + 1 - θ) + f (n + 1 + θ)) ≤
      f (1 - |θ|) + 2 * ∑' n : ℕ, f (n + 1) - f 1 := by
  let p (n : ℕ) := f (n + 1 + |θ|)
  let q (n : ℕ) := f (n + 1 - |θ|)
  let r (n : ℕ) := f (n + 1)
  have hp (n : ℕ) : 0 ≤ p n := hn _ (by positivity)
  have hq (n : ℕ) : 0 ≤ q n := hn _ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h (n : ℕ) : p n + q (n + 1) ≤ r n + r (n + 1) := by
    simpa only [p, q, r, Nat.cast_add, Nat.cast_one] using
      hf.add_sub_le_add (by positivity : 0 < (n : ℝ) + 1) ⟨abs_nonneg θ, hθ.le⟩
  have hr : Summable r := hs
  have hr' := hr.add ((summable_nat_add_iff 1).mpr hr)
  have hp' : Summable p := Summable.of_nonneg_of_le hp
    (fun n ↦ (le_add_of_nonneg_right (hq (n + 1))).trans (h n)) hr'
  have hq' : Summable (fun n ↦ q (n + 1)) := Summable.of_nonneg_of_le (fun n ↦ hq _)
    (fun n ↦ (le_add_of_nonneg_left (hp n)).trans (h n)) hr'
  have hq₀ := (summable_nat_add_iff 1).mp hq'
  have he : (fun n : ℕ ↦ f (n + 1 - θ) + f (n + 1 + θ)) = fun n ↦ q n + p n := by
    ext n
    rcases abs_cases θ with h | h <;> simp [p, q, h.1, add_comm, sub_eq_add_neg]
  rw [he]
  refine ⟨hq₀.add hp', ?_⟩
  have hb := (hp'.add hq').tsum_le_tsum h hr'
  rw [hp'.tsum_add hq', hr.tsum_add ((summable_nat_add_iff 1).mpr hr)] at hb
  rw [hq₀.tsum_add hp', hq₀.tsum_eq_zero_add]
  rw [show f (1 - |θ|) = q 0 by simp [q], show f 1 = r 0 by simp [r]]
  change _ ≤ q 0 + 2 * ∑' n, r n - r 0
  linarith only [hb, hr.tsum_eq_zero_add]

theorem Real.summable_shift_pair_pow {k : ℕ} (hk : 1 < k) {θ : ℝ} (hθ : |θ| < 1) :
    Summable (fun n : ℕ ↦ 1 / (n + 1 - θ)^k + 1 / (n + 1 + θ)^k) ∧
    ∑' n : ℕ, (1 / (n + 1 - θ)^k + 1 / (n + 1 + θ)^k) ≤
      1 / (1 - |θ|)^k + 2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1)^k - 1 := by
  have h : ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ 1 / x ^ k) := by
    simpa only [zpow_neg, zpow_natCast, one_div] using
      (convexOn_zpow (𝕜 := ℝ) (-(k : ℤ)))
  simpa only [one_pow, div_one] using h.summable_shift_pair (fun _ _ ↦ by positivity)
    (summable_one_div_nat_add_one_pow hk) hθ
