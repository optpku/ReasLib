/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.RadialExpansion
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.ZeroFrequency
public import ReasLib.LinearAlgebra.Matrix.PosDef.Sylvester
public import ReasLib.LinearAlgebra.Matrix.PosDef.LowerBound
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Radial remainder of the ADMM supply symbol

The discounted symbol equals the unit-discount symbol plus `1 - α` times
a matrix remainder. The remainder extends continuously to unit discount
for nonzero complex arguments. At zero frequency, balanced first moments
identify its value at unit discount with the first-order diagonal. For positive
relaxation this gives a uniform positive lower bound near that frequency for
discounts below one. Compactness gives a uniform lower bound on the remainder
over the full unit circle for discounts from one half up to one.
-/

@[expose] public section

open scoped BigOperators ComplexOrder

namespace ADMM.UnitCircle

/-- Constructed matrix divided difference of the actual discounted supply. -/
noncomputable def supplyRadialRemainder {ℓ : ℕ} (c : LagWeights ℓ)
    (γ α : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j ↦ (supplySymbol_radialExpansion c γ i j).remainder α z

/-- Exact polynomial radial expansion; its remainder is defined also at `α=1`. -/
theorem supplySymbol_radial_identity {ℓ : ℕ} (c : LagWeights ℓ) (α γ : ℝ) (z : ℂ) :
    supplySymbol c α γ z = supplySymbol c 1 γ z +
      ((1 - α : ℝ) : ℂ) • supplyRadialRemainder c γ α z := by
  ext i j
  exact (supplySymbol_radialExpansion c γ i j).identity α z

/-- For `α ≤ 1`, pointwise scalar lower bounds `a` for the unit-discount
supply and `b` for its radial remainder give the scalar lower bound
`a + (1 - α) * b` for the actual discounted supply. -/
theorem supplySymbol_radial_lower_bound {ℓ : ℕ} (c : LagWeights ℓ)
    {α γ a b : ℝ} (ha : α ≤ 1) (z : ℂ)
    (hQ : (supplySymbol c 1 γ z -
      (a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef)
    (hR : (supplyRadialRemainder c γ α z -
      (b : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef) :
    (supplySymbol c α γ z -
      ((a + (1 - α) * b : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
  have h := hQ.add (hR.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ha)))
  convert! h using 1
  rw [supplySymbol_radial_identity]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

/-- The constructed remainder is jointly continuous off the pole `z=0`. -/
theorem supplyRadialRemainder_continuousAt {ℓ : ℕ} (c : LagWeights ℓ)
    (γ : ℝ) (p : ℝ × ℂ) (hp : p.2 ≠ 0) :
    ContinuousAt (fun q : ℝ × ℂ ↦ supplyRadialRemainder c γ q.1 q.2) p := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  exact (supplySymbol_radialExpansion c γ i j).continuous_remainder p hp

/-- Away from `α=1`, the remainder is the usual radial quotient. -/
theorem supplyRadialRemainder_eq_quotient {ℓ : ℕ} (c : LagWeights ℓ)
    (γ α : ℝ) (z : ℂ) (hα : α ≠ 1) (i j : Fin 2) :
    supplyRadialRemainder c γ α z i j =
      (supplySymbol c α γ z i j - supplySymbol c 1 γ z i j) /
        ((1 - α : ℝ) : ℂ) := by
  have ha : ((1 - α : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (Ne.symm hα)
  apply (eq_div_iff ha).mpr
  have h := (supplySymbol_radialExpansion c γ i j).identity α z
  change _ = _ + _ * supplyRadialRemainder c γ α z i j at h
  rw [h]
  ring

/-- At unit discount and zero frequency, balanced first moments identify the
continuous remainder with the first-order diagonal of the supply embedded in
the complex matrices. -/
theorem supplyRadialRemainder_one_one {ℓ : ℕ} (c : LagWeights ℓ) (γ : ℝ)
    (hbalance : BalancedMoments c) :
    supplyRadialRemainder c γ 1 1 =
      (zeroFrequencyFirstOrder c γ).map (algebraMap ℝ ℂ) := by
  ext i j
  have hc : ContinuousAt (fun α : ℝ ↦ supplyRadialRemainder c γ α 1 i j) 1 :=
    ((supplySymbol_radialExpansion c γ i j).continuous_remainder (1, 1)
      one_ne_zero).comp (f := fun α : ℝ ↦ (α, (1 : ℂ))) (x := (1 : ℝ))
      (continuousAt_id.prodMk continuousAt_const)
  have hEq : (fun α : ℝ ↦ supplyRadialRemainder c γ α 1 i j) =ᶠ[nhdsWithin 1 {1}ᶜ]
      (fun α : ℝ ↦ supplySymbol c α γ 1 i j / ((1 - α : ℝ) : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with α hα
    have ha : α ≠ 1 := by simpa using hα
    simpa using supplyRadialRemainder_eq_quotient c γ α 1 ha i j
  have hq := tendsto_supplySymbol_zeroFrequency_quotient c γ hbalance i j
  have hr : Filter.Tendsto (fun α : ℝ ↦ supplyRadialRemainder c γ α 1 i j)
      (nhdsWithin 1 {1}ᶜ) (nhds (supplyRadialRemainder c γ 1 1 i j)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hr (hq.congr' hEq.symm)

/-- The remainder is Hermitian whenever its radial quotient is defined. -/
theorem supplyRadialRemainder_isHermitian {ℓ : ℕ} (c : LagWeights ℓ)
    (γ α : ℝ) (z : ℂ) (hα : α ≠ 1) :
    (supplyRadialRemainder c γ α z).IsHermitian := by
  have heq : supplyRadialRemainder c γ α z =
      (((1 - α : ℝ) : ℂ))⁻¹ • (supplySymbol c α γ z - supplySymbol c 1 γ z) := by
    ext i j
    rw [supplyRadialRemainder_eq_quotient c γ α z hα]
    simp [div_eq_mul_inv, mul_comm]
  rw [heq]
  apply ((supplySymbol_isHermitian c α γ z).sub
    (supplySymbol_isHermitian c 1 γ z)).smul
  simp [isSelfAdjoint_iff]

/-- For positive `γ` and balanced first moments, the radial remainder has a
uniform positive lower bound in a joint neighborhood of `(1, 1)` wherever
`α ≠ 1`. The remainder remains continuous at unit discount there. -/
theorem supplyRadialRemainder_locally_coercive {ℓ : ℕ} (c : LagWeights ℓ)
    {γ : ℝ} (hγ : 0 < γ) (hbalance : BalancedMoments c) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ p : ℝ × ℂ in nhds (1, 1), p.1 ≠ 1 →
      (supplyRadialRemainder c γ p.1 p.2 -
        (η : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef := by
  let η := min c.omega (c.omega * γ) / 2
  have hm : 0 < min c.omega (c.omega * γ) :=
    lt_min c.omega_pos (mul_pos c.omega_pos hγ)
  have hη : 0 < η := div_pos hm (by norm_num)
  have hηω : η < c.omega := by
    have hmin := min_le_left c.omega (c.omega * γ)
    dsimp [η]
    linarith
  have hηγ : η < c.omega * γ := by
    have hmin := min_le_right c.omega (c.omega * γ)
    dsimp [η]
    linarith
  let A (p : ℝ × ℂ) := supplyRadialRemainder c γ p.1 p.2 -
    (η : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hc : ContinuousAt A ((1 : ℝ), (1 : ℂ)) :=
    (supplyRadialRemainder_continuousAt c γ (1, 1) one_ne_zero).sub continuousAt_const
  have hc00 : ContinuousAt (fun p ↦ (A p 0 0).re) ((1 : ℝ), (1 : ℂ)) :=
    Complex.continuous_re.continuousAt.comp
      ((continuousAt_pi.mp (continuousAt_pi.mp hc 0)) 0)
  have hcd : ContinuousAt (fun p ↦ (A p).det.re) ((1 : ℝ), (1 : ℂ)) :=
    Complex.continuous_re.continuousAt.comp
      ((continuous_id.matrix_det).continuousAt.comp hc)
  have h00 : 0 < (A (1, 1) 0 0).re := by
    simpa [A, supplyRadialRemainder_one_one c γ hbalance, zeroFrequencyFirstOrder]
      using sub_pos.mpr hηω
  have hd : 0 < (A (1, 1)).det.re := by
    simpa [A, supplyRadialRemainder_one_one c γ hbalance,
      zeroFrequencyFirstOrder, Matrix.det_fin_two]
      using mul_pos (sub_pos.mpr hηω) (sub_pos.mpr hηγ)
  refine ⟨η, hη, ?_⟩
  filter_upwards [hc00.tendsto.eventually_const_lt h00,
    hcd.tendsto.eventually_const_lt hd] with p hp00 hpd
  intro hp
  apply Matrix.IsHermitian.posDef_of_sylvester_fin_two ?_ hp00 hpd
  apply (supplyRadialRemainder_isHermitian c γ p.1 p.2 hp).sub
  apply Matrix.isHermitian_one.smul
  simp [isSelfAdjoint_iff]

/-- Compactness bounds every entry of the actual constructed radial remainder
uniformly in a fixed terminal discount interval and on the whole unit circle. -/
theorem supplyRadialRemainder_entries_bounded {ℓ : ℕ} (c : LagWeights ℓ) (γ : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ α : ℝ, 1 / 2 ≤ α → α ≤ 1 →
      ∀ z : ℂ, ‖z‖ = 1 → ∀ i j : Fin 2,
        ‖supplyRadialRemainder c γ α z i j‖ ≤ B := by
  let K : Set (ℝ × ℂ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_sphere (0 : ℂ) 1)
  let f : (ℝ × ℂ) → (Fin 2 → Fin 2 → ℂ) :=
    fun p ↦ supplyRadialRemainder c γ p.1 p.2
  have hf : ContinuousOn f K := by
    intro p hp
    apply (supplyRadialRemainder_continuousAt c γ p ?_).continuousWithinAt
    have hz : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp.2
    exact norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨max B 1, lt_of_lt_of_le (by norm_num) (le_max_right B 1), ?_⟩
  intro α ha0 ha1 z hz i j
  have hp : (α, z) ∈ K := by
    exact ⟨⟨ha0, ha1⟩, by simpa [Metric.mem_sphere, dist_zero_right] using hz⟩
  exact (norm_le_pi_norm (f (α, z) i) j).trans
    ((norm_le_pi_norm (f (α, z)) i).trans ((hB (α, z) hp).trans (le_max_left B 1)))

/-- A single positive scalar shift makes the constructed radial remainder positive
semidefinite throughout the unit circle for discounts in `[1 / 2, 1)`, including
frequencies away from zero. -/
theorem supplyRadialRemainder_uniform_lower_bound {ℓ : ℕ}
    (c : LagWeights ℓ) (γ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ α : ℝ, 1 / 2 ≤ α → α < 1 →
      ∀ z : ℂ, ‖z‖ = 1 →
        (supplyRadialRemainder c γ α z +
          (M : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
  obtain ⟨B, hB, hbound⟩ := supplyRadialRemainder_entries_bounded c γ
  refine ⟨4 * B, by positivity, ?_⟩
  intro α ha0 ha1 z hz
  exact (Matrix.IsHermitian.posDef_add_smul_one_of_entry_bound
    (supplyRadialRemainder_isHermitian c γ α z ha1.ne) hB
    (hbound α ha0 ha1.le z hz)).posSemidef

end ADMM.UnitCircle
