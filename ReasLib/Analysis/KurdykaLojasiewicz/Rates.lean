/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ReasLib.Analysis.KurdykaLojasiewicz.LocalConvergence
import ReasLib.Analysis.Convergence.GeometricRate
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence rates from power Kurdyka–Łojasiewicz bounds

For a convergent metric-space sequence, sufficient decrease controls the
squared step by the drop in the objective gap. The lagged power inequality
bounds a power of the next gap by the current step.

Exponent zero forces a constant tail. Exponents in `(0, 1 / 2]` give
geometric decay of distance to the limit. For `1 / 2 < θ < 1`, the distance
is bounded by a constant times `(j + 1) ^ (-((1 - θ) / (2 * θ - 1)))`.
-/

public section

open Filter Set
open scoped Topology

namespace KurdykaLojasiewicz

/-- Once a nonnegative descent gap vanishes, the sequence
is constant on a tail and that constant is its limit. -/
private lemma eventually_eq_of_zero_gap {X : Type*} [MetricSpace X] {w : ℕ → X} {p : X}
    {r : ℕ → ℝ} {a : ℝ} (hw : Tendsto w atTop (𝓝 p)) (ha : 0 < a)
    (hr : ∀ j, 0 ≤ r j) (hDrop : ∀ j, a * dist (w j) (w (j + 1)) ^ 2 ≤ r j - r (j + 1))
    {N : ℕ} (hN : r N = 0) : w =ᶠ[atTop] fun _ ↦ p := by
  -- Propagate the zero gap and zero step together along the tail.
  have hTail : ∀ j, N ≤ j → r j = 0 ∧ w j = w N := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact ⟨hN, rfl⟩
    | succ j _ ih =>
      have h := hDrop j
      rw [ih.1, zero_sub] at h
      have hs := mul_nonneg ha.le (sq_nonneg (dist (w j) (w (j + 1))))
      have hZero : dist (w j) (w (j + 1)) = 0 := by
        by_contra hne
        exact (not_lt_of_ge (h.trans (neg_nonpos.mpr (hr _)))) (mul_pos ha (sq_pos_of_ne_zero hne))
      exact ⟨le_antisymm (neg_nonneg.mp (hs.trans h)) (hr _),
        (dist_eq_zero.mp hZero).symm.trans ih.2⟩
  have heq : w =ᶠ[atTop] fun _ ↦ w N := (eventually_ge_atTop N).mono fun j hj ↦ (hTail j hj).2
  have hLimit := tendsto_nhds_unique hw (tendsto_const_nhds.congr' heq.symm)
  simpa only [hLimit] using heq

/-- A nonnegative budget whose drop pays the next step
bounds the distance remaining to the limit. -/
private lemma dist_limit_le_budget {X : Type*} [MetricSpace X] {w : ℕ → X} {p : X}
    (hw : Tendsto w atTop (𝓝 p)) {P : ℕ → ℝ} {j : ℕ} (hP : ∀ n, j ≤ n → 0 ≤ P n)
    (hDrop : ∀ n, j ≤ n → dist (w (n + 1)) (w (n + 2)) + P (n + 1) ≤ P n) :
    dist (w (j + 1)) p ≤ P j := by
  -- Keep the unused budget in each finite triangle inequality, then pass to the limit.
  have hTri : ∀ n, j ≤ n → dist (w (j + 1)) (w (n + 1)) + P n ≤ P j := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp only [dist_self, zero_add, le_refl]
    | succ n hn ih =>
      linarith only [ih, hDrop n hn, dist_triangle (w (j + 1)) (w (n + 1)) (w (n + 2))]
  have hLim : Tendsto (fun n ↦ dist (w (j + 1)) (w (n + 1))) atTop
      (𝓝 (dist (w (j + 1)) p)) := by
    have hConst : Tendsto (fun _ : ℕ ↦ w (j + 1)) atTop (𝓝 (w (j + 1))) := tendsto_const_nhds
    simpa only [Function.comp_apply] using
      hConst.dist (hw.comp (tendsto_add_atTop_nat 1))
  apply le_of_tendsto hLim
  filter_upwards [eventually_ge_atTop j] with n hn
  linarith only [hTri n hn, hP n hn]

/-- On a positive KL tail with gaps at most one, distance
to the limit is bounded by the preceding gap raised to `min (1 / 2) (1 - θ)`. -/
private lemma dist_bound_of_power_gap {X : Type*} [MetricSpace X] {w : ℕ → X} {p : X}
    (hw : Tendsto w atTop (𝓝 p)) {r : ℕ → ℝ} {a B θ : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hθ : θ ∈ Ico 0 1)
    (hr : ∀ j, 0 < r j) (hrLim : Tendsto r atTop (𝓝 0))
    (hDrop : ∀ j, a * dist (w j) (w (j + 1)) ^ 2 ≤ r j - r (j + 1))
    (hLag : ∀ᶠ j in atTop, r (j + 1) ^ θ ≤ B * dist (w j) (w (j + 1))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, dist (w (j + 1)) p ≤ C * r j ^ min (1 / 2) (1 - θ) := by
  let d j := dist (w j) (w (j + 1))
  let P j := r (j + 1) ^ (1 - θ)
  let b := B / (1 - θ)
  have hb : 0 < b := div_pos hB (sub_pos.mpr hθ.2)
  have hAnti : Antitone r := antitone_nat_of_succ_le fun j ↦
    sub_nonneg.mp ((mul_nonneg ha.le (sq_nonneg _)).trans (hDrop j))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hLag
  have hTwo (n : ℕ) (hn : N ≤ n) : 2 * d (n + 1) ≤ d n + b / a * (P n - P (n + 1)) := by
    -- A tangent inequality for the power converts the next descent into a potential drop.
    let s := r (n + 1)
    let t := r (n + 2)
    let D := (1 - θ) / s ^ θ
    have hs : 0 < s := hr _
    have ht : 0 < t := hr _
    have hts : t ≤ s := hAnti (Nat.le_succ (n + 1))
    have hsp : 0 < s ^ θ := Real.rpow_pos_of_pos hs _
    have hD : 0 ≤ D := (div_pos (sub_pos.mpr hθ.2) hsp).le
    have hDeriv : deriv (fun x : ℝ ↦ x ^ (1 - θ)) s = D := by
      have h := (Real.hasDerivAt_rpow_const (p := 1 - θ) (Or.inl hs.ne')).deriv
      have he : 1 - θ - 1 = -θ := by ring
      rw [h, he, Real.rpow_neg hs.le]
      simp only [D, div_eq_mul_inv]
    have hTangent : D * (s - t) ≤ s ^ (1 - θ) - t ^ (1 - θ) := by
      rcases hts.eq_or_lt with heq | hlt
      · rw [heq, sub_self, sub_self, mul_zero]
      have hDiff := (@Real.hasDerivAt_rpow_const s (1 - θ) (Or.inl hs.ne')).differentiableAt
      have hSlope := (Real.concaveOn_rpow (sub_nonneg.mpr hθ.2.le)
        (sub_le_self 1 hθ.1)).deriv_le_slope ht.le hs.le hlt hDiff
      rw [slope_def_field, hDeriv] at hSlope
      exact (le_div_iff₀ (sub_pos.mpr hlt)).mp hSlope
    have hKL : 1 ≤ D * (b * d n) := by
      have heq : D * (b * d n) = (B * d n) / s ^ θ := by
        dsimp only [D, b]
        field_simp [(sub_pos.mpr hθ.2).ne', hsp.ne']
      rw [heq]
      exact (le_div_iff₀ hsp).mpr ((one_mul (s ^ θ)).le.trans (hN n hn))
    exact KurdykaLojasiewicz.two_step_length_of_kl ha dist_nonneg hb.le hKL
      ((mul_le_mul_of_nonneg_left (hDrop (n + 1)) hD).trans hTangent)
  have hBudget (j : ℕ) (hj : N ≤ j) : dist (w (j + 1)) p ≤ d j + b / a * P j := by
    apply @dist_limit_le_budget _ _ _ _ hw (fun n ↦ d n + b / a * P n)
    · intro n _
      exact add_nonneg dist_nonneg (mul_nonneg (div_nonneg hb.le ha.le)
        (Real.rpow_nonneg (hr _).le _))
    · intro n hn
      linarith only [hTwo n (hj.trans hn)]
  refine ⟨1 / Real.sqrt a + b / a,
    add_pos (one_div_pos.mpr (Real.sqrt_pos.2 ha)) (div_pos hb ha), ?_⟩
  filter_upwards [eventually_ge_atTop N, hrLim.eventually_lt_const zero_lt_one] with j hj hj1
  have hStep : d j ≤ (1 / Real.sqrt a) * r j ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, one_div_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.2 ha)]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt (hr j).le, mul_comm]
    exact (hDrop j).trans (sub_le_self _ (hr _).le)
  have hPot : P j ≤ r j ^ (1 - θ) :=
    Real.rpow_le_rpow (hr _).le (hAnti (Nat.le_succ j)) (sub_nonneg.mpr hθ.2.le)
  have hHalf := Real.rpow_le_rpow_of_exponent_ge (hr j) hj1.le (min_le_left (1 / 2 : ℝ) (1 - θ))
  have hPower := Real.rpow_le_rpow_of_exponent_ge (hr j) hj1.le (min_le_right (1 / 2 : ℝ) (1 - θ))
  have hSqrtInv : 0 ≤ 1 / Real.sqrt a := one_div_nonneg.mpr (Real.sqrt_nonneg a)
  rw [add_mul]
  exact (hBudget j hj).trans (add_le_add
    (hStep.trans (mul_le_mul_of_nonneg_left hHalf hSqrtInv))
    (mul_le_mul_of_nonneg_left (hPot.trans hPower) (div_nonneg hb.le ha.le)))

/-- A bound by a positive weight on a tail extends to
all indices under consideration after increasing the coefficient. -/
private lemma exists_mul_bound_of_eventually {f g : ℕ → ℝ} {s : Set ℕ}
    (hg : ∀ n ∈ s, 0 < g n) {C : ℝ} (hC : ∀ᶠ n in atTop, f n ≤ C * g n) :
    ∃ D : ℝ, 0 < D ∧ ∀ n ∈ s, f n ≤ D * g n := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  -- The sum of absolute ratios dominates every missing prefix ratio.
  let S := ∑ i ∈ Finset.range N, |f i / g i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨max 1 C + S, add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (le_max_left _ _)) hS,
    fun n hn ↦ ?_⟩
  rcases le_or_gt N n with h | h
  · exact (hN n h).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_add_of_nonneg_right hS)) (hg n hn).le)
  apply (div_le_iff₀ (hg n hn)).mp
  have hs : |f n / g n| ≤ S := Finset.single_le_sum
    (fun i _ ↦ abs_nonneg (f i / g i)) (Finset.mem_range.mpr h)
  exact (le_abs_self _).trans (hs.trans (le_add_of_nonneg_left
    (zero_le_one.trans (le_max_left _ _))))

/-- A lagged power bound and sufficient decrease yield
a one-step recurrence involving the doubled exponent. -/
private lemma power_gap_recurrence {a B u v d θ : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hv : 0 < v) (hd : 0 ≤ d) (hDrop : a * d ^ 2 ≤ u - v) (hLag : v ^ θ ≤ B * d) :
    (a / B ^ 2) * v ^ (2 * θ) ≤ u - v := by
  -- Square the residual inequality and then apply descent.
  have hs := (sq_le_sq₀ (Real.rpow_nonneg hv.le θ) (mul_nonneg hB.le hd)).mpr hLag
  have he : θ * ((2 : ℕ) : ℝ) = 2 * θ := by
    push_cast
    ring
  rw [← Real.rpow_mul_natCast hv.le, he, mul_pow] at hs
  calc
    (a / B ^ 2) * v ^ (2 * θ) ≤ (a / B ^ 2) * (B ^ 2 * d ^ 2) :=
      mul_le_mul_of_nonneg_left hs (div_nonneg ha.le (sq_nonneg B))
    _ = a * d ^ 2 := by field_simp [hB.ne']
    _ ≤ u - v := hDrop

/-- An inverse power increases by a uniform positive
amount under a superlinear gap recurrence on the unit interval. -/
private lemma inv_power_gap_growth {κ p : ℝ} (hκ : 0 < κ) (hp : 0 < p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {u v : ℝ}, 0 < v → v ≤ u → u ≤ 1 →
      κ * v ^ (p + 1) ≤ u - v → δ ≤ v ^ (-p) - u ^ (-p) := by
  have hTwo : (1 : ℝ) < 2 ^ p := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow zero_le_one one_lt_two hp
  refine ⟨min (p * κ * (2 : ℝ) ^ (-(p + 1))) ((2 : ℝ) ^ p - 1),
    lt_min (mul_pos (mul_pos hp hκ) (Real.rpow_pos_of_pos zero_lt_two _)) (sub_pos.mpr hTwo),
    fun {u v} hv hvu hu hRec ↦ ?_⟩
  have huPos := hv.trans_le hvu
  -- For comparable gaps the mean value theorem gives the needed increment.
  by_cases hClose : u ≤ 2 * v
  · have hDrop := (mul_pos hκ (Real.rpow_pos_of_pos hv (p + 1))).trans_le hRec
    have hlt := sub_pos.mp hDrop
    have hDeriv (t : ℝ) (ht : v ≤ t) :=
      @Real.hasDerivAt_rpow_const t (-p) (Or.inl (hv.trans_le ht).ne')
    obtain ⟨t, ht, hSlope⟩ := exists_deriv_eq_slope (fun x : ℝ ↦ x ^ (-p)) hlt
      (fun x hx ↦ (hDeriv x hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hDeriv x hx.1.le).differentiableAt.differentiableWithinAt)
    rw [(hDeriv t ht.1.le).deriv] at hSlope
    have hEq := (eq_div_iff hDrop.ne').mp hSlope
    have hExp : -p - 1 = -(p + 1) := by ring
    rw [hExp] at hEq
    have hNonpos : -(p + 1) ≤ 0 := neg_nonpos.mpr (add_nonneg hp.le zero_le_one)
    have hPower := Real.rpow_le_rpow_of_nonpos (hv.trans ht.1) (ht.2.le.trans hClose) hNonpos
    have hMul : (2 * v) ^ (-(p + 1)) * (κ * v ^ (p + 1)) =
        κ * (2 : ℝ) ^ (-(p + 1)) := by
      rw [Real.mul_rpow zero_le_two hv.le, Real.rpow_neg hv.le]
      field_simp [(Real.rpow_pos_of_pos hv (p + 1)).ne']
    have hLower := mul_le_mul hPower hRec (mul_nonneg hκ.le (Real.rpow_nonneg hv.le _))
      (Real.rpow_nonneg (hv.trans ht.1).le (-(p + 1)))
    rw [hMul] at hLower
    refine (min_le_left _ _).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hLower hp.le, hEq]
  -- Otherwise a factor of two already gives a fixed gain, since the gaps are at most one.
  have hDouble : 2 * v ≤ u := le_of_not_ge hClose
  have hh := Real.rpow_le_rpow_of_nonpos (mul_pos zero_lt_two hv) hDouble (neg_nonpos.mpr hp.le)
  have hFactor : (2 * v) ^ (-p) * (2 : ℝ) ^ p = v ^ (-p) := by
    rw [Real.mul_rpow zero_le_two hv.le, Real.rpow_neg zero_le_two]
    field_simp [(Real.rpow_pos_of_pos zero_lt_two p).ne']
  have hCompare := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg zero_le_two p)
  rw [hFactor] at hCompare
  have hOne := Real.one_le_rpow_of_pos_of_le_one_of_nonpos huPos hu (neg_nonpos.mpr hp.le)
  have hGain := mul_le_mul_of_nonneg_left hOne (sub_nonneg.mpr hTwo.le)
  refine (min_le_right _ _).trans ?_
  nlinarith only [hCompare, hGain]

/-- A uniform increment of the inverse power gives a
polynomial upper bound on the original positive gaps. -/
private lemma polynomial_gap_bound {r : ℕ → ℝ} {p δ : ℝ} (hp : 0 < p) (hδ : 0 < δ)
    (hr : ∀ n, 0 < r n) (hStep : ∀ᶠ n in atTop, δ ≤ r (n + 1) ^ (-p) - r n ^ (-p)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, r n ≤ A * ((n + 2 : ℕ) : ℝ) ^ (-1 / p) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hStep
  have hTel (j : ℕ) : δ * (j : ℝ) ≤ r (N + j) ^ (-p) := by
    -- The initial inverse gap is nonnegative; sum the increments from there.
    induction j with
    | zero => simpa only [Nat.cast_zero, mul_zero] using Real.rpow_nonneg (hr (N + 0)).le (-p)
    | succ j ih =>
      rw [Nat.cast_succ, Nat.add_succ]
      linarith only [ih, hN (N + j) (Nat.le_add_right N j)]
  refine ⟨(δ / 2) ^ (-1 / p), Real.rpow_pos_of_pos (half_pos hδ) _,
    eventually_atTop.mpr ⟨2 * N + 2, ?_⟩⟩
  intro n hn
  have hnN : N ≤ n := by omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnN
  have hIndices : N + j + 2 ≤ 2 * j := by omega
  have hJ : ((N + j + 2 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast hIndices
  have hIndexPos : 0 < N + j + 2 := by omega
  have hBase : 0 < (δ / 2) * ((N + j + 2 : ℕ) : ℝ) :=
    mul_pos (half_pos hδ) (Nat.cast_pos.mpr hIndexPos)
  have hLower : (δ / 2) * ((N + j + 2 : ℕ) : ℝ) ≤ r (N + j) ^ (-p) := by
    linarith only [mul_le_mul_of_nonneg_left hJ (half_pos hδ).le, hTel j]
  have hExp : -1 / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_one) hp.le
  have h := Real.rpow_le_rpow_of_nonpos hBase hLower hExp
  rw [← Real.rpow_mul (hr _).le, Real.mul_rpow (half_pos hδ).le (Nat.cast_nonneg _)] at h
  have heq : -p * (-1 / p) = 1 := by field_simp [hp.ne']
  rwa [heq, Real.rpow_one] at h

variable {X : Type*} [MetricSpace X] {w : ℕ → X} {p : X}
    {r : ℕ → ℝ} {a B θ : ℝ}

/-- With exponent zero, sufficient decrease and a lagged power bound force a
convergent sequence with nonnegative gaps to attain its limit on a tail. -/
theorem eventually_eq_of_zero_power_gap
    (hw : Tendsto w atTop (𝓝 p)) (ha : 0 < a) (hB : 0 < B)
    (hr : ∀ j, 0 ≤ r j) (_hrLim : Tendsto r atTop (𝓝 0))
    (hDrop : ∀ j, a * dist (w j) (w (j + 1)) ^ 2 ≤ r j - r (j + 1))
    (hLag : ∀ᶠ j in atTop, 0 < r (j + 1) → r (j + 1) ^ θ ≤ B * dist (w j) (w (j + 1))) (hθ : θ = 0) :
    w =ᶠ[atTop] fun _ ↦ p := by
  -- At exponent zero a positive gap requires a step bounded away from zero.
  have hd : Tendsto (fun j ↦ dist (w j) (w (j + 1))) atTop (𝓝 0) := by
    simpa only [dist_self, Function.comp_apply] using hw.dist (hw.comp (tendsto_add_atTop_nat 1))
  have hHit : ∃ j, r j = 0 := by
    obtain ⟨j, hj, hs⟩ := (hLag.and (hd.eventually_lt_const (one_div_pos.mpr hB))).exists
    refine ⟨j + 1, (hr _).eq_or_lt.resolve_right ?_ |>.symm⟩
    intro hp
    have h := hj hp
    rw [hθ, Real.rpow_zero, ← div_le_iff₀' hB] at h
    exact h.not_gt hs
  obtain ⟨N, hN⟩ := hHit
  exact eventually_eq_of_zero_gap hw ha hr hDrop hN

/-- Sufficient decrease and a lagged KL power bound with exponent in `(0, 1 / 2]`
give a geometric distance bound at every index of a convergent sequence. -/
theorem geometric_rate_of_power_gap
    (hw : Tendsto w atTop (𝓝 p)) (ha : 0 < a) (hB : 0 < B)
    (hr : ∀ j, 0 ≤ r j) (hrLim : Tendsto r atTop (𝓝 0))
    (hDrop : ∀ j, a * dist (w j) (w (j + 1)) ^ 2 ≤ r j - r (j + 1))
    (hLag : ∀ᶠ j in atTop, 0 < r (j + 1) → r (j + 1) ^ θ ≤ B * dist (w j) (w (j + 1))) (hθ : θ ∈ Ioc 0 (1 / 2)) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ j, dist (w j) p ≤ C * q ^ j := by
  have hHalfLt : (1 / 2 : ℝ) < 1 := half_lt_self zero_lt_one
  have hθ' : θ ∈ Ico 0 1 := ⟨hθ.1.le, hθ.2.trans_lt hHalfLt⟩
  suffices ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ D : ℝ,
      ∀ᶠ k in atTop, dist (w k) p ≤ D * τ ^ k by
    obtain ⟨τ, hτ, hτ1, D, hD⟩ := this
    obtain ⟨C, hC, hBound⟩ :=
      exists_mul_bound_of_eventually (s := univ) (fun j _ ↦ pow_pos hτ j) hD
    exact ⟨C, τ, hC, hτ, hτ1, fun j ↦ hBound j (mem_univ j)⟩
  -- A zero gap gives a constant tail.
  by_cases hHit : ∃ j, r j = 0
  · obtain ⟨j, hj⟩ := hHit
    refine ⟨1 / 2, half_pos zero_lt_one, hHalfLt, 0, ?_⟩
    filter_upwards [eventually_eq_of_zero_gap hw ha hr hDrop hj] with k hk
    change w k = p at hk
    simp [hk]
  have hrPos j : 0 < r j := (hr j).lt_of_ne fun h ↦ hHit ⟨j, h.symm⟩
  have hLag' : ∀ᶠ j in atTop, r (j + 1) ^ θ ≤ B * dist (w j) (w (j + 1)) :=
    hLag.mono fun j hj ↦ hj (hrPos _)
  let κ := a / B ^ 2
  let q := (1 + κ)⁻¹
  have hκ : 0 < κ := div_pos ha (sq_pos_of_pos hB)
  have hκ1 : 0 < 1 + κ := by positivity
  have hq : 0 < q := inv_pos.mpr hκ1
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ hκ)
  -- Below one, the doubled power bounds the gap itself, giving geometric contraction.
  have hContract : ∀ᶠ j in atTop, r (j + 1) ≤ q * r j := by
    filter_upwards [hLag', (hrLim.comp (tendsto_add_atTop_nat 1)).eventually_lt_const zero_lt_one]
      with j hj hSmall
    have hRec := power_gap_recurrence ha hB (hrPos (j + 1)) dist_nonneg (hDrop j) hj
    have hExponent : 2 * θ ≤ 1 := by linarith only [hθ.2]
    have hPow : r (j + 1) ≤ r (j + 1) ^ (2 * θ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (hrPos (j + 1))
        hSmall.le hExponent
    have hs := (mul_le_mul_of_nonneg_left hPow hκ.le).trans hRec
    rw [inv_mul_eq_div, le_div_iff₀ hκ1]
    linarith only [hs]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hContract
  have hFactor : 1 - (1 - q) = q := by ring
  have hShift : HasGeometricRateOfConvergence (fun j ↦ r (N + j)) (1 - q) (r N) := by
    refine HasGeometricRateOfConvergence.of_step_bound (sub_le_self 1 hq.le) ?_ ?_
    · simp
    · intro j
      rw [hFactor]
      simpa only [Nat.add_succ] using hN (N + j) (Nat.le_add_right N j)
  let A := r N / q ^ N
  have hA : 0 < A := div_pos (hrPos N) (pow_pos hq N)
  have hGap : ∀ᶠ j in atTop, r j ≤ A * q ^ j := by
    filter_upwards [eventually_ge_atTop N] with j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    have h := hShift k
    change r (N + k) ≤ r N * (1 - (1 - q)) ^ k at h
    rw [hFactor] at h
    dsimp only [A]
    rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hq N).ne']
    exact h
  obtain ⟨C, hC, hDist⟩ := dist_bound_of_power_gap hw ha hB hθ' hrPos hrLim hDrop hLag'
  let τ := Real.sqrt q
  have hτ : 0 < τ := Real.sqrt_pos.2 hq
  have hτ1 : τ < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hq.le hq1
  have hExp : min (1 / 2 : ℝ) (1 - θ) = 1 / 2 := by
    apply min_eq_left
    linarith only [hθ.2]
  have hTail : ∀ᶠ j in atTop, dist (w (j + 1)) p ≤ C * Real.sqrt A * τ ^ j := by
    filter_upwards [hGap, hDist] with j hj hd
    rw [hExp, ← Real.sqrt_eq_rpow] at hd
    have hs := Real.sqrt_le_sqrt hj
    have hSqrtPow : Real.sqrt (q ^ j) = τ ^ j := calc
      Real.sqrt (q ^ j) = q ^ ((j : ℝ) * (1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_natCast_mul hq.le]
      _ = τ ^ j := by
        rw [mul_comm, Real.rpow_mul_natCast hq.le, ← Real.sqrt_eq_rpow]
    rw [Real.sqrt_mul hA.le, hSqrtPow] at hs
    rw [mul_assoc]
    exact hd.trans (mul_le_mul_of_nonneg_left hs hC.le)
  -- Absorb the successor shift into the coefficient.
  obtain ⟨K, hK⟩ := eventually_atTop.mp hTail
  refine ⟨τ, hτ, hτ1, C * Real.sqrt A / τ, eventually_atTop.mpr ⟨K + 1, ?_⟩⟩
  intro k hk
  cases k with
  | zero => omega
  | succ j =>
    rw [pow_succ, mul_comm (τ ^ j) τ, ← mul_assoc, div_mul_cancel₀ _ hτ.ne']
    exact hK j (Nat.le_of_succ_le_succ hk)

/-- Sufficient decrease and a lagged KL power bound with exponent in `(1 / 2, 1)`
give distance decay of order `(j + 1) ^ (-((1 - θ) / (2 * θ - 1)))` for a
convergent sequence. -/
theorem polynomial_rate_of_power_gap
    (hw : Tendsto w atTop (𝓝 p)) (ha : 0 < a) (hB : 0 < B)
    (hr : ∀ j, 0 ≤ r j) (hrLim : Tendsto r atTop (𝓝 0))
    (hDrop : ∀ j, a * dist (w j) (w (j + 1)) ^ 2 ≤ r j - r (j + 1))
    (hLag : ∀ᶠ j in atTop, 0 < r (j + 1) → r (j + 1) ^ θ ≤ B * dist (w j) (w (j + 1))) (hθ : θ ∈ Ioo (1 / 2) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, dist (w j) p ≤
      C * ((j + 1 : ℕ) : ℝ) ^ (-((1 - θ) / (2 * θ - 1))) := by
  have hθ' : θ ∈ Ico 0 1 := ⟨(half_pos zero_lt_one).le.trans hθ.1.le, hθ.2⟩
  let exponent := 2 * θ - 1
  have hp : 0 < exponent := by
    dsimp only [exponent]
    linarith only [hθ.1]
  suffices ∃ D : ℝ, ∀ᶠ k in atTop,
      dist (w k) p ≤ D * ((k + 1 : ℕ) : ℝ) ^ (-((1 - θ) / exponent)) by
    obtain ⟨D, hD⟩ := this
    obtain ⟨C, hC, hBound⟩ := exists_mul_bound_of_eventually (s := univ)
      (fun j _ ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos j)) _) hD
    exact ⟨C, hC, fun j ↦ hBound j (mem_univ j)⟩
  by_cases hHit : ∃ j, r j = 0
  · obtain ⟨j, hj⟩ := hHit
    refine ⟨0, ?_⟩
    filter_upwards [eventually_eq_of_zero_gap hw ha hr hDrop hj] with k hk
    change w k = p at hk
    simp [hk]
  have hrPos j : 0 < r j := (hr j).lt_of_ne fun h ↦ hHit ⟨j, h.symm⟩
  have hLag' : ∀ᶠ j in atTop, r (j + 1) ^ θ ≤ B * dist (w j) (w (j + 1)) :=
    hLag.mono fun j hj ↦ hj (hrPos _)
  have hAnti : Antitone r := antitone_nat_of_succ_le fun j ↦
    sub_nonneg.mp ((mul_nonneg ha.le (sq_nonneg _)).trans (hDrop j))
  obtain ⟨δ, hδ, hInc⟩ := inv_power_gap_growth (div_pos ha (sq_pos_of_pos hB)) hp
  have hStep : ∀ᶠ j in atTop, δ ≤ r (j + 1) ^ (-exponent) - r j ^ (-exponent) := by
    filter_upwards [hLag', hrLim.eventually_lt_const zero_lt_one] with j hj hSmall
    apply hInc (hrPos _) (hAnti (Nat.le_succ j)) hSmall.le
    have heq : exponent + 1 = 2 * θ := by
      dsimp only [exponent]
      ring
    rw [heq]
    exact power_gap_recurrence ha hB (hrPos _) dist_nonneg (hDrop j) hj
  obtain ⟨A, hA, hGap⟩ := polynomial_gap_bound hp hδ hrPos hStep
  obtain ⟨C, hC, hDist⟩ := dist_bound_of_power_gap hw ha hB hθ' hrPos hrLim hDrop hLag'
  -- Raise the gap estimate to `1 - θ`; the polynomial bound uses the unshifted index.
  have hExp : min (1 / 2 : ℝ) (1 - θ) = 1 - θ := by
    apply min_eq_right
    linarith only [hθ.1]
  have hTail : ∀ᶠ j in atTop, dist (w (j + 1)) p ≤
      (C * A ^ (1 - θ)) * ((j + 2 : ℕ) : ℝ) ^ (-((1 - θ) / exponent)) := by
    filter_upwards [hGap, hDist] with j hj hd
    rw [hExp] at hd
    have hPow := Real.rpow_le_rpow (hr j) hj (sub_nonneg.mpr hθ.2.le)
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul (Nat.cast_nonneg _)] at hPow
    have heq : -1 / exponent * (1 - θ) = -((1 - θ) / exponent) := by ring
    rw [heq] at hPow
    exact hd.trans ((mul_le_mul_of_nonneg_left hPow hC.le).trans_eq (mul_assoc _ _ _).symm)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hTail
  refine ⟨C * A ^ (1 - θ), eventually_atTop.mpr ⟨K + 1, ?_⟩⟩
  intro k hk
  cases k with
  | zero => omega
  | succ j => exact hK j (Nat.le_of_succ_le_succ hk)

end KurdykaLojasiewicz
