module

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
