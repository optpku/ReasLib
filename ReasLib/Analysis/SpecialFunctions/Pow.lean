module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.ENNReal.Real

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

public section

open scoped Topology

/-- The real-power map on the product of positive real bases and real exponents is continuous. -/
public theorem Real.continuous_rpow_Ioi_prod :
    Continuous (fun p : Set.Ioi (0 : ℝ) × ℝ => ((p.1 : ℝ) ^ p.2)) := by
  have hBase :
      Continuous (fun p : Set.Ioi (0 : ℝ) × ℝ => ((p.1 : Set.Ioi (0 : ℝ)) : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hExp : Continuous (fun p : Set.Ioi (0 : ℝ) × ℝ => p.2) :=
    continuous_snd
  have hSide : ∀ p : Set.Ioi (0 : ℝ) × ℝ, ((p.1 : ℝ) ≠ 0 ∨ 0 < p.2) :=
    fun p => Or.inl (ne_of_gt p.1.property)
  simpa using hBase.rpow hExp hSide

/-- A logarithmic lower bound on the natural index makes the scaled geometric term with
base `1 / 2` at most a given positive tolerance. -/
public theorem Real.geometric_term_le_epsilon_of_log_bound
    {a0 ε : ℝ} (ha0 : 0 < a0) (hε : 0 < ε) {m : ℕ}
    (hlog :
      (2 / Real.log 2) * (Real.log a0 + Real.log (1 / ε)) ≤ (m : ℝ)) :
    ((1 / 2 : ℝ) ^ ((m : ℝ) / 2)) * a0 ≤ ε := by
  -- Convert the threshold into a bound on the logarithm of `a0 * (1 / ε)`.
  have hlog2_pos : 0 < Real.log 2 := by
    exact Real.log_pos (by norm_num)
  have hscaled :
      Real.log a0 + Real.log (1 / ε) ≤ ((m : ℝ) / 2) * Real.log 2 := by
    have hquot :
        (2 * (Real.log a0 + Real.log (1 / ε))) / Real.log 2 ≤ (m : ℝ) := by
      have hrewrite :
          (2 / Real.log 2) * (Real.log a0 + Real.log (1 / ε)) =
            (2 * (Real.log a0 + Real.log (1 / ε))) / Real.log 2 := by
        ring
      rw [hrewrite] at hlog
      exact hlog
    have hmul :
        2 * (Real.log a0 + Real.log (1 / ε)) ≤ (m : ℝ) * Real.log 2 := by
      exact (div_le_iff₀ hlog2_pos).mp hquot
    calc
      Real.log a0 + Real.log (1 / ε) =
          (2 * (Real.log a0 + Real.log (1 / ε))) / 2 := by
        ring
      _ ≤ ((m : ℝ) * Real.log 2) / 2 := by
        exact div_le_div_of_nonneg_right hmul (by norm_num)
      _ = ((m : ℝ) / 2) * Real.log 2 := by
        ring
  -- Compare the logarithms of the concrete quantities appearing in the target inequality.
  have hlog_compare :
      Real.log (a0 * (1 / ε)) ≤ Real.log ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
    rw [show Real.log (a0 * (1 / ε)) = Real.log (a0 * (ε⁻¹)) by simp [one_div]]
    rw [Real.log_mul ha0.ne' (inv_ne_zero hε.ne')]
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    simpa [one_div] using hscaled
  have hmul_le :
      a0 * (1 / ε) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) := by
    exact (Real.log_le_log_iff (mul_pos ha0 (one_div_pos.mpr hε))
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)).mp hlog_compare
  -- Rewrite the target as a division by `2 ^ (m / 2)` and divide the previous inequality.
  have hpow_pos : 0 < (2 : ℝ) ^ ((m : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hbound :
      a0 / ((2 : ℝ) ^ ((m : ℝ) / 2)) ≤ ε := by
    have hmul_eps : a0 ≤ ε * ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
      calc
        a0 = (a0 * (1 / ε)) * ε := by
          field_simp [hε.ne']
        _ ≤ ((2 : ℝ) ^ ((m : ℝ) / 2)) * ε := by
          gcongr
        _ = ε * ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
          ring
    exact (div_le_iff₀ hpow_pos).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmul_eps)
  have hhalf :
      (1 / 2 : ℝ) ^ ((m : ℝ) / 2) = ((2 : ℝ) ^ ((m : ℝ) / 2))⁻¹ := by
    rw [show (1 / 2 : ℝ) = ((2 : ℝ)⁻¹) by norm_num, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    ((1 / 2 : ℝ) ^ ((m : ℝ) / 2)) * a0 = a0 / ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
      rw [hhalf]
      ring
    _ ≤ ε := hbound

/-- Every positive real number has a positive root of each positive natural degree. -/
public theorem Real.exists_pos_pow_eq {k : ℕ} (hk : 0 < k) {y : ℝ} (hy : 0 < y) :
    ∃ x : ℝ, 0 < x ∧ x ^ k = y := by
  exact ⟨y ^ ((k : ℝ)⁻¹), Real.rpow_pos_of_pos hy _,
    Real.rpow_inv_natCast_pow hy.le (Nat.ne_of_gt hk)⟩

open scoped BigOperators Topology

namespace Real

/-- For a nonnegative real `c`, the roots `(c^n)^(1 / (n + 1))`, viewed in
`ℝ≥0∞`, tend to `c`. -/
lemma root_const_pow_tendsto_const {c : ℝ} (hc : 0 ≤ c) :
    Filter.Tendsto
      (fun n : ℕ =>
        ENNReal.ofReal (Real.rpow (c ^ n) (1 / (n + 1 : ℝ)))) Filter.atTop
      (𝓝 (ENNReal.ofReal c)) := by
  refine ENNReal.tendsto_ofReal ?_
  have hpow :
      Filter.Tendsto (fun n : ℕ => Real.rpow c ((n : ℝ) / (n + 1))) Filter.atTop
        (𝓝 (Real.rpow c 1)) := by
    refine Filter.Tendsto.rpow ?_ (tendsto_natCast_div_add_atTop (1 : ℝ)) ?_
    · exact tendsto_const_nhds
    · exact Or.inr (by norm_num)
  have hpow' :
      Filter.Tendsto (fun n : ℕ => Real.rpow (c ^ n) (1 / (n + 1 : ℝ))) Filter.atTop
        (𝓝 (Real.rpow c 1)) := by
    refine hpow.congr' ?_
    exact Filter.Eventually.of_forall (fun n => by
      simpa [Real.rpow_eq_pow, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        (Real.rpow_natCast_mul hc n (1 / (n + 1 : ℝ))))
  simpa [Real.rpow_one] using hpow'

end Real

@[expose] public section

/-- The function `x ↦ |x|^3` on `ℝ`. -/
def Real.absCube : ℝ → ℝ :=
  fun x => |x| ^ (3 : ℕ)

/-- The natural absolute cube agrees with the real power of exponent three. -/
private lemma Real.absCube_eq_absRpowThree :
    Real.absCube = fun x : ℝ => |x| ^ (3 : ℝ) := by
  funext x
  simp [Real.absCube]

/-- The derivative of the absolute cube at `x` is `3 * x * |x|`. -/
lemma Real.hasDerivAt_absCube (x : ℝ) :
    HasDerivAt Real.absCube (3 * x * |x|) x := by
  have hRpow := hasDerivAt_abs_rpow x (by norm_num : (1 : ℝ) < 3)
  have hDerivEq : 3 * |x| ^ ((3 : ℝ) - 2) * x = 3 * x * |x| := by
    calc
      3 * |x| ^ ((3 : ℝ) - 2) * x = 3 * |x| ^ (1 : ℝ) * x := by norm_num
      _ = 3 * |x| * x := by simp [Real.rpow_one]
      _ = 3 * x * |x| := by ring
  have hMain : HasDerivAt (fun y : ℝ => |y| ^ (3 : ℝ)) (3 * x * |x|) x :=
    hRpow.congr_deriv hDerivEq
  simpa [Real.absCube_eq_absRpowThree] using hMain

/-- The function `x ↦ x * |x|` has derivative `2 * |x|` at every real point. -/
lemma Real.hasDerivAt_mul_abs (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * |y|) (2 * |x|) x := by
  by_cases hx0 : x = 0
  · subst hx0
    have hZero : HasDerivAt (fun y : ℝ => y * |y|) 0 0 := by
      refine (hasDerivAt_iff_tendsto_slope_zero).2 ?_
      have hAbs : Filter.Tendsto (fun t : ℝ => |t|) (nhdsWithin (0 : ℝ) ({0}ᶜ)) (nhds (0 : ℝ)) := by
        have hcont : Continuous (fun t : ℝ => |t|) := continuous_abs
        simpa using hcont.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) ({0}ᶜ) ≤ nhds (0 : ℝ))
      have hEq :
          (fun t : ℝ => t⁻¹ • ((0 + t) * |0 + t| - 0 * |0|)) =ᶠ[nhdsWithin (0 : ℝ) ({0}ᶜ)]
            (fun t : ℝ => |t|) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : t ≠ 0 := by simpa using ht
        calc
          t⁻¹ • ((0 + t) * |0 + t| - 0 * |0|) = t⁻¹ * (t * |t|) := by simp [smul_eq_mul]
          _ = (t⁻¹ * t) * |t| := by ring
          _ = |t| := by simp [ht0]
      have hSlope :
          Filter.Tendsto (fun t : ℝ => t⁻¹ • ((0 + t) * |0 + t| - 0 * |0|))
            (nhdsWithin (0 : ℝ) ({0}ᶜ)) (nhds (0 : ℝ)) :=
        Filter.Tendsto.congr' hEq.symm hAbs
      exact hSlope
    exact hZero.congr_deriv (by simp)
  · by_cases hxpos : 0 < x
    · have hMul : HasDerivAt (fun y : ℝ => y * |y|) (1 * |x| + x * 1) x := by
        exact (hasDerivAt_id x).mul (hasDerivAt_abs_pos hxpos)
      have hDerivEq : 1 * |x| + x * 1 = 2 * |x| := by
        rw [abs_of_pos hxpos]
        ring
      exact hMul.congr_deriv hDerivEq
    · have hxneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hxpos) hx0
      have hMul : HasDerivAt (fun y : ℝ => y * |y|) (1 * |x| + x * (-1)) x := by
        exact (hasDerivAt_id x).mul (hasDerivAt_abs_neg hxneg)
      have hDerivEq : 1 * |x| + x * (-1) = 2 * |x| := by
        rw [abs_of_neg hxneg]
        ring
      exact hMul.congr_deriv hDerivEq

/-- The derivative of the first derivative of the absolute cube at `x` is `6 * |x|`. -/
lemma Real.hasDerivAt_deriv_absCube (x : ℝ) :
    HasDerivAt (deriv Real.absCube) (6 * |x|) x := by
  have hDerivAbsCube : deriv Real.absCube = fun y : ℝ => 3 * y * |y| := by
    funext y
    exact (Real.hasDerivAt_absCube y).deriv
  have hCore : HasDerivAt (fun y : ℝ => 3 * y * |y|) (3 * (2 * |x|)) x := by
    simpa [mul_assoc] using (Real.hasDerivAt_mul_abs x).const_mul 3
  have hMain : HasDerivAt (deriv Real.absCube) (3 * (2 * |x|)) x := by
    simpa [hDerivAbsCube] using hCore
  exact hMain.congr_deriv (by ring)

/-- The function `x ↦ 6 * |x|` is not differentiable at zero. -/
private lemma Real.not_differentiableAt_six_mul_abs_zero :
    ¬DifferentiableAt ℝ (fun x : ℝ => 6 * |x|) 0 := by
  intro h
  have hAbs : DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
    simpa [mul_assoc] using h.const_mul (1 / (6 : ℝ))
  exact not_differentiableAt_abs_zero hAbs

/-- The absolute cube and its first derivative are differentiable everywhere, with derivatives `3 * x * |x|` and `6 * |x|`, while its second derivative is not differentiable at zero. -/
theorem Real.absCube_twiceDifferentiable_and_not_threeTimesDifferentiableAt_zero :
    Differentiable ℝ Real.absCube ∧
      Differentiable ℝ (deriv Real.absCube) ∧
        (∀ x : ℝ, deriv Real.absCube x = 3 * x * |x|) ∧
          (∀ x : ℝ, deriv (deriv Real.absCube) x = 6 * |x|) ∧
            ¬DifferentiableAt ℝ (deriv (deriv Real.absCube)) 0 := by
  have hDiffAbsCube : Differentiable ℝ Real.absCube := by
    intro x
    exact (Real.hasDerivAt_absCube x).differentiableAt
  have hDerivFormula : ∀ x : ℝ, deriv Real.absCube x = 3 * x * |x| := by
    intro x
    exact (Real.hasDerivAt_absCube x).deriv
  have hHasDerivDerivAbsCube : ∀ x : ℝ, HasDerivAt (deriv Real.absCube) (6 * |x|) x := by
    intro x
    exact Real.hasDerivAt_deriv_absCube x
  have hDiffDerivAbsCube : Differentiable ℝ (deriv Real.absCube) := by
    intro x
    exact (hHasDerivDerivAbsCube x).differentiableAt
  have hSecondDerivFormula : ∀ x : ℝ, deriv (deriv Real.absCube) x = 6 * |x| := by
    intro x
    exact (hHasDerivDerivAbsCube x).deriv
  have hNotDiffAtZero : ¬DifferentiableAt ℝ (deriv (deriv Real.absCube)) 0 := by
    intro h
    have hEq : deriv (deriv Real.absCube) = fun x : ℝ => 6 * |x| := by
      funext x
      exact hSecondDerivFormula x
    have hContradiction : DifferentiableAt ℝ (fun x : ℝ => 6 * |x|) 0 := by
      simpa [hEq] using h
    exact Real.not_differentiableAt_six_mul_abs_zero hContradiction
  exact ⟨hDiffAbsCube, hDiffDerivAbsCube, hDerivFormula, hSecondDerivFormula, hNotDiffAtZero⟩
