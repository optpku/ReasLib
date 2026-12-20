/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.Lifting
import all ReasLib.Optimization.IntegerProgramming.Lifting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

/-!
# GNS lifting for ordered covers

Recursive prefix sums and positive-part corrections define the flat and affine stages of
the GNS auxiliary lifting function. The stage bounds give superadditivity on the capacity
interval for a descending positive minimal cover with the first-stage margin condition.
-/

public section

namespace SequenceIndependentLifting.GNS

/-- The partial sums `μ_h = a₀ + ⋯ + a_{h-1}` of the ordered cover weights. -/
@[expose] def prefixSum
    (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | h + 1 => prefixSum a h + a h

/-- The initial partial sum is `μ₀ = 0`. -/
@[simp] theorem prefixSum_zero
    (a : ℕ → ℝ) :
    prefixSum a 0 = 0 :=
  rfl

/-- The partial sums satisfy the recursive relation
`μ_{h+1} = μ_h + a_h`. -/
@[simp] theorem prefixSum_succ
    (a : ℕ → ℝ)
    (h : ℕ) :
    prefixSum a (h + 1) = prefixSum a h + a h :=
  rfl

/-- The recursive prefix sum `prefixSum a h` equals the sum of the weights over `Finset.range h`. -/
theorem prefixSum_eq_sum_range
    (a : ℕ → ℝ)
    (h : ℕ) :
    prefixSum a h = (Finset.range h).sum fun i ↦ a i := by
  induction h with
  | zero =>
      simp
  | succ h ih =>
      rw [prefixSum_succ, Finset.sum_range_succ, ih]

/-- The excess weight `λ = μ_t - b` of a prefix cover of length `t` over capacity `b`. -/
@[expose] def coverExcess
    (a : ℕ → ℝ)
    (t : ℕ)
    (b : ℝ) : ℝ :=
  prefixSum a t - b

/-- The cover excess is the difference between the total prefix weight `μ_t` and capacity `b`. -/
theorem coverExcess_eq
    (a : ℕ → ℝ)
    (t : ℕ)
    (b : ℝ) :
    coverExcess a t b = prefixSum a t - b :=
  rfl

/-- The excess quantities `ρ_h = max (0, a_h - (a₀ - λ))` used in the GNS auxiliary lifting
function. -/
@[expose] def rho
    (a : ℕ → ℝ)
    (lam : ℝ) : ℕ → ℝ :=
  fun h ↦ max 0 (a h - (a 0 - lam))

/-- The correction at stage `h` is the positive part of `a_h - (a₀ - λ)`. -/
@[simp] theorem rho_apply
    (a : ℕ → ℝ)
    (lam : ℝ)
    (h : ℕ) :
    rho a lam h = max 0 (a h - (a 0 - lam)) :=
  rfl

/-- The constant stage interval `F_h = (μ_h - λ + ρ_h, μ_{h+1} - λ]` of the GNS lifting function. -/
@[expose] def flatPiece
    (μ ρ : ℕ → ℝ)
    (lam : ℝ)
    (h : ℕ) : Set ℝ :=
  Set.Ioc (μ h - lam + ρ h) (μ (h + 1) - lam)

/-- Membership in `flatPiece μ ρ λ h` means lying in the interval
`(μ_h - λ + ρ_h, μ_{h+1} - λ]`. -/
theorem mem_flatPiece_iff
    {μ ρ : ℕ → ℝ}
    {lam z : ℝ}
    {h : ℕ} :
    z ∈ flatPiece μ ρ lam h ↔ μ h - lam + ρ h < z ∧ z ≤ μ (h + 1) - lam := Iff.rfl

/-- The affine stage interval `S_h = (μ_h - λ, μ_h - λ + ρ_h]` of the GNS lifting function. -/
@[expose] def affinePiece
    (μ ρ : ℕ → ℝ)
    (lam : ℝ)
    (h : ℕ) : Set ℝ :=
  Set.Ioc (μ h - lam) (μ h - lam + ρ h)

/-- Membership in `affinePiece μ ρ λ h` means lying in the interval
`(μ_h - λ, μ_h - λ + ρ_h]`. -/
theorem mem_affinePiece_iff
    {μ ρ : ℕ → ℝ}
    {lam z : ℝ}
    {h : ℕ} :
    z ∈ affinePiece μ ρ lam h ↔ μ h - lam < z ∧ z ≤ μ h - lam + ρ h := Iff.rfl

-- Keep the evaluator name private while making it available to the exposed lifting formula.
set_option backward.privateInPublic true in
/-- At stage `h`, the piece value is `h` on the flat interval. Elsewhere it is the affine
interpolation on the affine interval for `h ≥ 1`, and zero at every remaining point. -/
private noncomputable def pieceValue
    (μ ρ : ℕ → ℝ)
    (lam z : ℝ)
    (h : ℕ) : ℝ :=
  @ite ℝ (z ∈ flatPiece μ ρ lam h) (Classical.propDecidable _) (h : ℝ)
    (@ite ℝ (1 ≤ h ∧ z ∈ affinePiece μ ρ lam h) (Classical.propDecidable _)
      ((h : ℝ) - (μ h - lam + ρ h - z) / ρ 1) 0)

-- The exposed formula uses the private stage evaluator to preserve definitional unfolding.
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- The GNS auxiliary lifting function is zero at the origin. Elsewhere it is the maximum
of zero and the piece values over the first `t` stages. -/
@[expose] noncomputable def liftingFunction
    (t : ℕ)
    (μ ρ : ℕ → ℝ)
    (lam : ℝ) : ℝ → ℝ :=
  fun z ↦
    @ite ℝ (z = 0) (Classical.propDecidable _) 0
      (sSup ({0} ∪ {r | ∃ h ∈ Finset.range t, r = pieceValue μ ρ lam z h}))

/-- The GNS auxiliary lifting function vanishes at the origin. -/
theorem liftingFunction_zero
    {t : ℕ}
    {μ ρ : ℕ → ℝ}
    {lam : ℝ} :
    liftingFunction t μ ρ lam 0 = 0 := by
  classical
  simp [liftingFunction]

/-- The finite set of stage values with zero adjoined is bounded above. -/
private theorem bddAbove_pieceValues
    (t : ℕ)
    (μ ρ : ℕ → ℝ)
    (lam z : ℝ) :
    BddAbove ({0} ∪ {r | ∃ h ∈ Finset.range t, r = pieceValue μ ρ lam z h}) := by
  have hfinite :
      ({r | ∃ h ∈ Finset.range t, r = pieceValue μ ρ lam z h} : Set ℝ).Finite := by
    refine ((Finset.finite_toSet (Finset.range t)).image (pieceValue μ ρ lam z)).subset ?_
    rintro r ⟨h, hh, rfl⟩
    exact ⟨h, by simpa using hh, rfl⟩
  have hzero : ({0} : Set ℝ).Finite := by simp
  exact hzero.bddAbove.union hfinite.bddAbove

/-- The auxiliary lifting function is everywhere nonnegative
because the defining supremum always contains the candidate value `0`. -/
theorem liftingFunction_nonneg
    {t : ℕ}
    {μ ρ : ℕ → ℝ}
    {lam z : ℝ} :
    0 ≤ liftingFunction t μ ρ lam z := by
  classical
  by_cases hz0 : z = 0
  · -- At the origin the lifting function is exactly `0`.
    simpa [hz0, liftingFunction_zero]
  · -- Away from the origin, the supremum is taken over a set containing the value `0`.
    have hmem :
        (0 : ℝ) ∈
          ({0} ∪ {r | ∃ h ∈ Finset.range t, r = pieceValue μ ρ lam z h}) :=
      Or.inl rfl
    simpa [liftingFunction, hz0] using
      (le_csSup (bddAbove_pieceValues t μ ρ lam z) hmem)

/-- Membership in `F_h` with `h < t` contributes the stage value `h` to the supremum defining
the auxiliary lifting function. -/
theorem le_liftingFunction_of_mem_flatPiece
    {t : ℕ}
    {μ ρ : ℕ → ℝ}
    {lam z : ℝ}
    {h : ℕ}
    (hh : h < t)
    (hz0 : z ≠ 0)
    (hz : z ∈ flatPiece μ ρ lam h) :
    (h : ℝ) ≤ liftingFunction t μ ρ lam z := by
  classical
  have hmem :
      (h : ℝ) ∈
        ({0} ∪ {r | ∃ k ∈ Finset.range t, r = pieceValue μ ρ lam z k}) := by
    right
    refine ⟨h, by simpa using hh, ?_⟩
    simp [pieceValue, hz]
  simpa [liftingFunction, hz0] using
    (le_csSup_of_le (bddAbove_pieceValues t μ ρ lam z) hmem le_rfl)

/-- Membership in `S_h` with `1 ≤ h < t` contributes the affine interpolation value to the
supremum defining the auxiliary lifting function. -/
theorem le_liftingFunction_of_mem_affinePiece
    {t : ℕ}
    {μ ρ : ℕ → ℝ}
    {lam z : ℝ}
    {h : ℕ}
    (h1 : 1 ≤ h)
    (hh : h < t)
    (hz0 : z ≠ 0)
    (hz : z ∈ affinePiece μ ρ lam h) :
    (h : ℝ) - (μ h - lam + ρ h - z) / ρ 1 ≤ liftingFunction t μ ρ lam z := by
  classical
  have hz_not_mem_F : z ∉ flatPiece μ ρ lam h := by
    intro hzF
    exact not_lt_of_ge hz.2 hzF.1
  have hmem :
      (h : ℝ) - (μ h - lam + ρ h - z) / ρ 1 ∈
        ({0} ∪ {r | ∃ k ∈ Finset.range t, r = pieceValue μ ρ lam z k}) := by
    right
    refine ⟨h, by simpa using hh, ?_⟩
    simp [pieceValue, hz_not_mem_F, h1, hz]
  simpa [liftingFunction, hz0] using
    (le_csSup_of_le (bddAbove_pieceValues t μ ρ lam z) hmem le_rfl)

/-- The partial sums `prefixSum a` are monotone on the prefix
`{0, …, t}` when the ordered cover weights are nonnegative. -/
theorem prefixSum_le_of_le
    {t : ℕ}
    {a : ℕ → ℝ}
    (ha_nonneg : ∀ ⦃h : ℕ⦄, h < t → 0 ≤ a h)
    {i j : ℕ}
    (hij : i ≤ j)
    (hj : j ≤ t) :
    prefixSum a i ≤ prefixSum a j := by
  -- Rewrite the partial sums as range sums and compare them by the inclusion `range i ⊆ range j`.
  rw [prefixSum_eq_sum_range, prefixSum_eq_sum_range]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro n hn
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hn) hij)
  · intro n hn _
    exact ha_nonneg (lt_of_lt_of_le (Finset.mem_range.mp hn) hj)

/-- Every `ρ_h` is nonnegative. -/
theorem rho_nonneg
    (a : ℕ → ℝ)
    (lam : ℝ)
    (h : ℕ) :
    0 ≤ rho a lam h := by
  simp [rho]

/-- The sequence `ρ_h` is antitone along the ordered cover. -/
theorem rho_antitone
    {t : ℕ}
    {a : ℕ → ℝ}
    {lam : ℝ}
    (ha_desc : ∀ ⦃i j : ℕ⦄, i ≤ j → j < t → a j ≤ a i)
    {i j : ℕ}
    (hij : i ≤ j)
    (hj : j < t) :
    rho a lam j ≤ rho a lam i := by
  -- The arguments of the `max` inherit the descending order of the cover weights.
  have harg : a j - (a 0 - lam) ≤ a i - (a 0 - lam) := by
    linarith [ha_desc hij hj]
  show max 0 (a j - (a 0 - lam)) ≤ max 0 (a i - (a 0 - lam))
  exact max_le_max le_rfl harg

/-- For nonnegative prefix weights with `λ ≤ a₀`, the lifting value at a nonzero point of
`F_h` with `h < t` equals the stage index `h`. -/
theorem liftingFunction_eq_of_mem_flatPiece
    {t : ℕ}
    {a : ℕ → ℝ}
    {lam z : ℝ}
    {h : ℕ}
    (ha_nonneg : ∀ ⦃k : ℕ⦄, k < t → 0 ≤ a k)
    (hlam_le_a0 : lam ≤ a 0)
    (hh : h < t)
    (hz0 : z ≠ 0)
    (hz : z ∈ flatPiece (prefixSum a) (rho a lam) lam h) :
    liftingFunction t (prefixSum a) (rho a lam) lam z = (h : ℝ) := by
  classical
  let μ := prefixSum a
  let ρ := rho a lam
  have hμsucc : ∀ k : ℕ, μ (k + 1) = μ k + a k := by
    intro k
    simpa [μ] using prefixSum_succ a k
  have hρ_nonneg : ∀ k : ℕ, 0 ≤ ρ k := by
    intro k
    simpa [ρ] using rho_nonneg a lam k
  have hz_left : μ h - lam < z := by
    have : μ h - lam + ρ h < z := hz.1
    linarith [hρ_nonneg h]
  have hz_le_stage : z ≤ μ (h + 1) - lam := hz.2
  have hlower :
      (h : ℝ) ≤ liftingFunction t μ ρ lam z :=
    le_liftingFunction_of_mem_flatPiece hh hz0 hz
  refine le_antisymm ?_ hlower
  -- Compare the supremum defining `g` against the unique active stage `h`.
  have hsSup_le :
      sSup ({0} ∪ {r | ∃ k ∈ Finset.range t, r = pieceValue μ ρ lam z k}) ≤ h := by
    refine csSup_le ?_ ?_
    exact ⟨0, Or.inl rfl⟩
    intro r hr
    rcases hr with rfl | hr
    · exact Nat.cast_nonneg h
    · rcases hr with ⟨k, hkMem, rfl⟩
      have hk : k < t := by
        simpa using hkMem
      by_cases hkh : k = h
      · subst k
        simpa [μ, ρ, pieceValue, hz]
      · by_cases hlt : k < h
        · have hk_stage : μ (k + 1) ≤ μ h :=
            prefixSum_le_of_le ha_nonneg (Nat.succ_le_of_lt hlt) (Nat.le_of_lt hh)
          have hρk_le_ak : ρ k ≤ a k := by
            by_cases hk_nonneg : 0 ≤ a k - (a 0 - lam)
            · have hbase : 0 ≤ a 0 - lam := sub_nonneg.mpr hlam_le_a0
              simp [ρ, hk_nonneg]
              linarith
            · have hk_lt0 : a k - (a 0 - lam) < 0 := lt_of_not_ge hk_nonneg
              have hak_nonneg : 0 ≤ a k := ha_nonneg hk
              simp [ρ, rho, hk_lt0.le]
              exact hak_nonneg
          have hz_not_mem_S : z ∉ affinePiece μ ρ lam k := by
            intro hzS
            have hz_upper : z ≤ μ (k + 1) - lam := by
              have : μ k - lam + ρ k ≤ μ (k + 1) - lam := by
                rw [hμsucc k]
                linarith
              exact le_trans hzS.2 this
            have : z ≤ μ h - lam := by
              linarith
            linarith
          have hz_not_mem_F : z ∉ flatPiece μ ρ lam k := by
            intro hzF
            have : z ≤ μ h - lam := by
              have : μ (k + 1) - lam ≤ μ h - lam := by
                linarith
              exact le_trans hzF.2 this
            linarith
          simpa [pieceValue, hz_not_mem_F, hz_not_mem_S] using
            (Nat.cast_nonneg h : (0 : ℝ) ≤ h)
        · have hgt : h < k := lt_of_le_of_ne (Nat.le_of_not_gt hlt) (by
            intro hEq
            apply hkh
            exact hEq.symm)
          have hk_stage : μ (h + 1) ≤ μ k :=
            prefixSum_le_of_le ha_nonneg (Nat.succ_le_of_lt hgt) (Nat.le_of_lt hk)
          have hz_stage : z ≤ μ k - lam := by
            linarith [hz_le_stage, hk_stage]
          have hz_not_mem_S : z ∉ affinePiece μ ρ lam k := by
            intro hzS
            exact not_lt_of_ge hz_stage hzS.1
          have hz_not_mem_F : z ∉ flatPiece μ ρ lam k := by
            intro hzF
            have hz_lower : μ k - lam < z := by
              have hρk_nonneg : 0 ≤ ρ k := hρ_nonneg k
              linarith [hzF.1]
            exact not_lt_of_ge hz_stage hz_lower
          simpa [pieceValue, hz_not_mem_F, hz_not_mem_S] using
            (Nat.cast_nonneg h : (0 : ℝ) ≤ h)
  simpa [liftingFunction, hz0] using hsSup_le

/-- For descending nonnegative prefix weights with `λ ≤ a₀` and `ρ₁ > 0`, the lifting value
at a nonzero point of `S_h` with `1 ≤ h < t` is `h - (μ_h - λ + ρ_h - z) / ρ₁`. -/
theorem liftingFunction_eq_of_mem_affinePiece
    {t : ℕ}
    {a : ℕ → ℝ}
    {lam z : ℝ}
    {h : ℕ}
    (ha_nonneg : ∀ ⦃k : ℕ⦄, k < t → 0 ≤ a k)
    (ha_desc : ∀ ⦃i j : ℕ⦄, i ≤ j → j < t → a j ≤ a i)
    (hlam_le_a0 : lam ≤ a 0)
    (h1 : 1 ≤ h)
    (hh : h < t)
    (hrho1_pos : 0 < rho a lam 1)
    (hz0 : z ≠ 0)
    (hz : z ∈ affinePiece (prefixSum a) (rho a lam) lam h) :
    liftingFunction t (prefixSum a) (rho a lam) lam z =
      (h : ℝ) -
        (prefixSum a h - lam + rho a lam h - z) /
          rho a lam 1 := by
  classical
  let μ := prefixSum a
  let ρ := rho a lam
  have hμsucc : ∀ k : ℕ, μ (k + 1) = μ k + a k := by
    intro k
    simpa [μ] using prefixSum_succ a k
  have hρ_nonneg : ∀ k : ℕ, 0 ≤ ρ k := by
    intro k
    simpa [ρ] using rho_nonneg a lam k
  have hρ_le_weight : ∀ ⦃k : ℕ⦄, k < t → ρ k ≤ a k := by
    intro k hk
    by_cases hk_nonneg : 0 ≤ a k - (a 0 - lam)
    · have hbase : 0 ≤ a 0 - lam := sub_nonneg.mpr hlam_le_a0
      simp [ρ, hk_nonneg]
      linarith
    · have hk_lt0 : a k - (a 0 - lam) < 0 := lt_of_not_ge hk_nonneg
      have hak_nonneg : 0 ≤ a k := ha_nonneg hk
      simp [ρ, rho, hk_lt0.le]
      exact hak_nonneg
  have hρh_le : ρ h ≤ ρ 1 := by
    simpa [ρ] using rho_antitone ha_desc h1 hh
  have hz_not_mem_F_h : z ∉ flatPiece μ ρ lam h := by
    intro hzF
    exact not_lt_of_ge hz.2 hzF.1
  have htarget_nonneg :
      0 ≤ (h : ℝ) - (μ h - lam + ρ h - z) / ρ 1 := by
    have hnum_nonneg : 0 ≤ μ h - lam + ρ h - z := by
      linarith [hz.2]
    have hnum_le : μ h - lam + ρ h - z ≤ ρ 1 := by
      have : μ h - lam + ρ h - z ≤ ρ h := by
        linarith [hz.1]
      linarith
    have hfrac_le : (μ h - lam + ρ h - z) / ρ 1 ≤ 1 := by
      have hnum_le' : μ h - lam + ρ h - z ≤ 1 * ρ 1 := by
        simpa using hnum_le
      simpa only using (div_le_iff₀ hrho1_pos).2 hnum_le'
    have hreal : (1 : ℝ) ≤ h := by
      exact_mod_cast h1
    linarith
  have hlower :
      (h : ℝ) - (μ h - lam + ρ h - z) / ρ 1 ≤
        liftingFunction t μ ρ lam z :=
    le_liftingFunction_of_mem_affinePiece h1 hh hz0 hz
  refine le_antisymm ?_ hlower
  -- Every other stage contributes `0`, so the active affine piece controls the supremum.
  have hsSup_le :
      sSup ({0} ∪ {r | ∃ k ∈ Finset.range t, r = pieceValue μ ρ lam z k}) ≤
        (h : ℝ) - (μ h - lam + ρ h - z) / ρ 1 := by
    refine csSup_le ?_ ?_
    exact ⟨0, Or.inl rfl⟩
    intro r hr
    rcases hr with rfl | hr
    · exact htarget_nonneg
    · rcases hr with ⟨k, hkMem, rfl⟩
      have hk : k < t := by
        simpa using hkMem
      by_cases hkh : k = h
      · subst k
        simpa [μ, ρ, pieceValue, hz_not_mem_F_h, h1, hz]
      · by_cases hlt : k < h
        · have hk_stage : μ (k + 1) ≤ μ h :=
            prefixSum_le_of_le ha_nonneg (Nat.succ_le_of_lt hlt) (Nat.le_of_lt hh)
          have hρk_le_ak : ρ k ≤ a k := by
            by_cases hk_nonneg : 0 ≤ a k - (a 0 - lam)
            · have hbase : 0 ≤ a 0 - lam := sub_nonneg.mpr hlam_le_a0
              simp [ρ, hk_nonneg]
              linarith
            · have hk_lt0 : a k - (a 0 - lam) < 0 := lt_of_not_ge hk_nonneg
              have hak_nonneg : 0 ≤ a k := ha_nonneg hk
              simp [ρ, rho, hk_lt0.le]
              exact hak_nonneg
          have hz_not_mem_S : z ∉ affinePiece μ ρ lam k := by
            intro hzS
            have hz_upper : z ≤ μ (k + 1) - lam := by
              have : μ k - lam + ρ k ≤ μ (k + 1) - lam := by
                rw [hμsucc k]
                linarith
              exact le_trans hzS.2 this
            have : z ≤ μ h - lam := by
              linarith
            linarith [hz.1]
          have hz_not_mem_F : z ∉ flatPiece μ ρ lam k := by
            intro hzF
            have : z ≤ μ h - lam := by
              have : μ (k + 1) - lam ≤ μ h - lam := by
                linarith
              exact le_trans hzF.2 this
            linarith [hz.1]
          have hk_le_target : (0 : ℝ) ≤ (h : ℝ) - (μ h - lam + ρ h - z) / ρ 1 :=
            htarget_nonneg
          simpa [pieceValue, hz_not_mem_F, hz_not_mem_S] using hk_le_target
        · have hgt : h < k := lt_of_le_of_ne (Nat.le_of_not_gt hlt) (by
            intro hEq
            apply hkh
            exact hEq.symm)
          have hk_stage : μ (h + 1) ≤ μ k :=
            prefixSum_le_of_le ha_nonneg (Nat.succ_le_of_lt hgt) (Nat.le_of_lt hk)
          have hz_stage : z ≤ μ k - lam := by
            have hz_stage_succ : z ≤ μ (h + 1) - lam := by
              rw [hμsucc h]
              linarith [hz.2, hρ_le_weight hh]
            linarith [hz_stage_succ, hk_stage]
          have hz_not_mem_S : z ∉ affinePiece μ ρ lam k := by
            intro hzS
            exact not_lt_of_ge hz_stage hzS.1
          have hz_not_mem_F : z ∉ flatPiece μ ρ lam k := by
            intro hzF
            have hz_lower : μ k - lam < z := by
              have hρk_nonneg : 0 ≤ ρ k := hρ_nonneg k
              have hk_lower : μ k - lam ≤ μ k - lam + ρ k := by
                linarith
              exact lt_of_le_of_lt hk_lower hzF.1
            exact not_lt_of_ge hz_stage hz_lower
          have hk_le_target : (0 : ℝ) ≤ (h : ℝ) - (μ h - lam + ρ h - z) / ρ 1 :=
            htarget_nonneg
          simpa [pieceValue, hz_not_mem_F, hz_not_mem_S] using hk_le_target
  simpa only [liftingFunction, ite_eq_right hz0] using hsSup_le

/-- Every tail block of the ordered cover is bounded by the initial
shifted block of the same length. -/
theorem prefixSum_tail_le_shifted
    {t : ℕ}
    {a : ℕ → ℝ}
    (ha_desc : ∀ ⦃i j : ℕ⦄, i ≤ j → j < t → a j ≤ a i)
    {h k : ℕ}
    (h1 : 1 ≤ h)
    (hkt : h + k ≤ t) :
    prefixSum a (h + k) - prefixSum a h ≤
      prefixSum a (k + 1) - a 0 := by
  -- Induct on the tail length and compare the newly added ordered weights.
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hhk : h + k < t := by omega
      have hdesc : a (h + k) ≤ a (k + 1) := by
        exact ha_desc (by omega) hhk
      -- Peel off the last summand on both partial sums and reuse the induction hypothesis.
      have hsucc : h + (k + 1) = h + k + 1 := by omega
      have ih' := ih (by omega)
      rw [hsucc, prefixSum_succ a (h + k), prefixSum_succ a (k + 1)]
      linarith

/-- The start of stage `h + k` is controlled by the start of stage `h`
and the cutpoint of stage `k`. -/
theorem stageStart_add_le
    {t : ℕ}
    {a : ℕ → ℝ}
    {lam : ℝ}
    (ha_desc : ∀ ⦃i j : ℕ⦄, i ≤ j → j < t → a j ≤ a i)
    {h k : ℕ}
    (h1 : 1 ≤ h)
    (k1 : 1 ≤ k)
    (hkt : h + k ≤ t) :
    prefixSum a (h + k) - lam ≤
      (prefixSum a h - lam) +
        (prefixSum a k - lam + rho a lam k) := by
  have htail : prefixSum a (h + k) - prefixSum a h ≤
      prefixSum a (k + 1) - a 0 :=
    prefixSum_tail_le_shifted ha_desc h1 hkt
  have hρ_lower : a k - (a 0 - lam) ≤ rho a lam k := by
    simpa [rho] using
      (le_max_right (0 : ℝ) (a k - (a 0 - lam)))
  -- Rewrite the shifted block and absorb the `a k - (a₀ - λ)` term into `ρ k`.
  rw [prefixSum_succ a k] at htail
  linarith

/-- For descending prefix weights, the start at the sum of two positive stage indices is
bounded above by the first stage’s cutpoint plus the second stage’s start. -/
theorem stageStart_add_le_symm
    {t : ℕ}
    {a : ℕ → ℝ}
    {lam : ℝ}
    (ha_desc : ∀ ⦃i j : ℕ⦄, i ≤ j → j < t → a j ≤ a i)
    {h k : ℕ}
    (h1 : 1 ≤ h)
    (k1 : 1 ≤ k)
    (hkt : h + k ≤ t) :
    prefixSum a (h + k) - lam ≤
      (prefixSum a h - lam + rho a lam h) +
        (prefixSum a k - lam) := by
  -- Reuse the left-handed bound after swapping the roles of `h` and `k`.
  simpa [Nat.add_comm, add_comm, add_left_comm, add_assoc] using
    (stageStart_add_le (t := t) (a := a) (lam := lam) ha_desc k1 h1
      (by simpa [Nat.add_comm] using hkt))

/-- The cutpoint of stage `h + k` is bounded by the sum of the
cutpoints of stages `h` and `k`. -/
theorem stageCutpoint_add_le
    {t : ℕ}
    {a : ℕ → ℝ}
    {lam : ℝ}
    (ha_desc : ∀ ⦃i j : ℕ⦄, i ≤ j → j < t → a j ≤ a i)
    {h k : ℕ}
    (h1 : 1 ≤ h)
    (k1 : 1 ≤ k)
    (hkt : h + k < t) :
    prefixSum a (h + k) - lam + rho a lam (h + k) ≤
      (prefixSum a h - lam + rho a lam h) +
        (prefixSum a k - lam + rho a lam k) := by
  have hstart :
      prefixSum a (h + k) - lam ≤
        (prefixSum a h - lam) +
          (prefixSum a k - lam + rho a lam k) :=
    stageStart_add_le (t := t) (a := a) (lam := lam) ha_desc h1 k1 hkt.le
  have hρ_tail :
      rho a lam (h + k) ≤ rho a lam h := by
    simpa using
      (rho_antitone (t := t) (a := a) (lam := lam) ha_desc (by omega) hkt)
  -- Add the antitone `ρ` estimate to the start inequality.
  linarith

/-- Every point in `(0, b]` lies either in `F₀` or in one of the
positive-stage pieces `S_h` or `F_h`. -/
theorem mem_piece_of_Ioc
    {t : ℕ}
    {a : ℕ → ℝ}
    {b z : ℝ}
    (ht0 : 0 < t)
    (hcover_sum : b < prefixSum a t)
    (hz0 : 0 < z)
    (hzb : z ≤ b) :
    let μ := prefixSum a
    let lam := coverExcess a t b
    let ρ := rho a lam
    z ∈ flatPiece μ ρ lam 0 ∨
      ∃ h, 1 ≤ h ∧ h < t ∧
        (z ∈ affinePiece μ ρ lam h ∨ z ∈ flatPiece μ ρ lam h) := by
  dsimp
  let μ := prefixSum a
  let lam := coverExcess a t b
  let ρ := rho a lam
  have hlam_pos : 0 < lam := by
    have : 0 < coverExcess a t b := by
      dsimp [coverExcess]
      linarith
    simpa [lam] using this
  have hμt : μ t - lam = b := by
    have : prefixSum a t - coverExcess a t b = b := by
      dsimp [coverExcess]
      ring
    simpa [μ, lam] using this
  have ht1 : t - 1 + 1 = t := by omega
  have hzt : z ≤ μ t - lam := by
    rw [hμt]
    exact hzb
  have hexists : ∃ j : ℕ, z ≤ μ (j + 1) - lam := by
    refine ⟨t - 1, ?_⟩
    simpa [ht1] using hzt
  let j : ℕ := Nat.find hexists
  have hzj : z ≤ μ (j + 1) - lam := Nat.find_spec hexists
  have hj_le : j ≤ t - 1 := by
    exact Nat.find_min' hexists (by simpa [ht1] using hzt)
  have hjt : j < t := by
    omega
  by_cases hj0 : j = 0
  · have hz_upper : z ≤ μ (0 + 1) - lam := by
      simpa [j, hj0] using hzj
    subst j
    left
    have hρ0 : ρ 0 = lam := by
      simp [ρ, rho, hlam_pos.le]
    -- The first piece starts at `0` because `ρ₀ = λ`.
    have hz_lower : μ 0 - lam + ρ 0 < z := by
      simpa [μ, hρ0] using hz0
    have hz_upper' : z ≤ μ 1 - lam := by
      simpa [μ] using hz_upper
    exact ⟨hz_lower, hz_upper'⟩
  · have hj1 : 1 ≤ j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hj0)
    have hnot_prev : ¬ z ≤ μ j - lam := by
      intro hzprev
      have hfind_le : j ≤ j - 1 := by
        have : Nat.find hexists ≤ j - 1 := by
          apply Nat.find_min'
          simpa [j, Nat.sub_add_cancel hj1] using hzprev
        simpa [j] using this
      omega
    have hz_left : μ j - lam < z := by
      linarith
    by_cases hq : z ≤ μ j - lam + ρ j
    · -- If `z` stays before the stage cutpoint, it lies in `S_j`.
      right
      refine ⟨j, hj1, hjt, Or.inl ?_⟩
      exact ⟨hz_left, hq⟩
    · -- Otherwise `z` lies between the cutpoint and the next stage start, hence in `F_j`.
      right
      refine ⟨j, hj1, hjt, Or.inr ?_⟩
      exact ⟨by linarith, hzj⟩

/-- Each cutpoint correction `ρ_h` stays below the corresponding cover
weight `a_h` when the excess satisfies `λ ≤ a₀`. -/
theorem rho_le_weight
    {t : ℕ}
    {a : ℕ → ℝ}
    {lam : ℝ}
    (ha_nonneg : ∀ ⦃h : ℕ⦄, h < t → 0 ≤ a h)
    (hlam_le_a0 : lam ≤ a 0)
    {h : ℕ}
    (hh : h < t) :
    rho a lam h ≤ a h := by
  -- Split on whether the defining `max` for `ρ_h` is active.
  by_cases harg : 0 ≤ a h - (a 0 - lam)
  · have hbase : 0 ≤ a 0 - lam := sub_nonneg.mpr hlam_le_a0
    simp [rho, harg]
    linarith
  · have hlt : a h - (a 0 - lam) < 0 := lt_of_not_ge harg
    have hah_nonneg : 0 ≤ a h := ha_nonneg hh
    simp [rho, hlt.le]
    exact hah_nonneg

/-- Moving the positive-part correction from a larger weight to a
smaller weight can only increase the corrected sum. -/
private theorem shiftedMax_exchange
    {x y θ : ℝ}
    (hyx : y ≤ x) :
    y + max 0 (x - θ) ≤ x + max 0 (y - θ) := by
  -- Compare the two positive parts by splitting on whether the shifted weights cross the cutoff.
  have hshift : y - θ ≤ x - θ := by
    linarith
  by_cases hy : 0 ≤ y - θ
  · have hx : 0 ≤ x - θ := le_trans hy hshift
    rw [max_eq_right hx, max_eq_right hy]
    linarith
  · have hy' : y - θ ≤ 0 := le_of_not_ge hy
    by_cases hx : 0 ≤ x - θ
    · rw [max_eq_right hx, max_eq_left hy']
      linarith
    · have hx' : x - θ ≤ 0 := le_of_not_ge hx
      rw [max_eq_left hx', max_eq_left hy']
      linarith

/-- Advancing one stage lowers the raw weight enough to compensate for
the change in the cutpoint correction. -/
theorem succWeight_add_rho_le_weight_add_succRho
    {t : ℕ}
    {a : ℕ → ℝ}
    {lam : ℝ}
    (ha_desc : ∀ ⦃i j : ℕ⦄, i ≤ j → j < t → a j ≤ a i)
    {k : ℕ}
    (hk : k + 1 < t) :
    a (k + 1) + rho a lam k ≤
      a k + rho a lam (k + 1) := by
  -- Apply the generic exchange inequality to the ordered neighboring weights.
  have hdesc : a (k + 1) ≤ a k := ha_desc (Nat.le_succ k) hk
  simpa [rho] using
    (shiftedMax_exchange (x := a k) (y := a (k + 1)) (θ := a 0 - lam) hdesc)

/-- Moving the distinguished correction `ρ₁` from the first positive
weight to a later ordered weight keeps the corrected sum below the stage-`h` correction. -/
private theorem weight_add_rho1_le_weight1_add_rho
    {t : ℕ}
    {a : ℕ → ℝ}
    {lam : ℝ}
    (ha_desc : ∀ ⦃i j : ℕ⦄, i ≤ j → j < t → a j ≤ a i)
    {h : ℕ}
    (h1 : 1 ≤ h)
    (hh : h < t) :
    a h + rho a lam 1 ≤ a 1 + rho a lam h := by
  -- Compare the ordered weights `a₁` and `a_h` in the generic exchange inequality.
  have hdesc : a h ≤ a 1 := ha_desc h1 hh
  simpa [rho] using
    (shiftedMax_exchange (x := a 1) (y := a h) (θ := a 0 - lam) hdesc)

/-- Every positive-stage tail keeps a full `ρ₁` of slack when it is
compared with the shifted initial prefix of the same length. -/
private theorem tail_add_rho1_le_shiftedPrefix
    {t : ℕ}
    {a : ℕ → ℝ}
    {lam : ℝ}
    (ha_desc : ∀ ⦃i j : ℕ⦄, i ≤ j → j < t → a j ≤ a i)
    {h k : ℕ}
    (h1 : 1 ≤ h)
    (k1 : 1 ≤ k)
    (hkt : h + k ≤ t) :
    prefixSum a (h + k) - prefixSum a h + rho a lam 1 ≤
      prefixSum a (k + 1) - a 0 + rho a lam h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le k1
  induction m with
  | zero =>
      -- The one-step tail is exactly the exchanged weight inequality.
      simpa [prefixSum_succ, add_comm, add_left_comm, add_assoc] using
        (weight_add_rho1_le_weight1_add_rho
          (t := t) (a := a) (lam := lam) ha_desc h1 (by omega))
  | succ m ih =>
      have hm_lt : h + (m + 1) < t := by
        omega
      have hdesc : a (h + (m + 1)) ≤ a (m + 2) := by
        exact ha_desc (by omega) hm_lt
      have ih' :
          prefixSum a (h + (m + 1)) - prefixSum a h +
              rho a lam 1 ≤
            prefixSum a (m + 2) - a 0 + rho a lam h :=
        by
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
            ih (by omega) (by omega)
      -- Peel off the last summand on both sides and compare the newly added weights.
      have hleft :
          prefixSum a (h + (1 + (m + 1))) - prefixSum a h +
              rho a lam 1 =
            (prefixSum a (h + (m + 1)) - prefixSum a h +
                rho a lam 1) +
              a (h + (m + 1)) := by
        rw [show h + (1 + (m + 1)) = (h + (m + 1)) + 1 by omega,
          prefixSum_succ a (h + (m + 1))]
        ring
      have hright :
          prefixSum a (1 + (m + 1) + 1) - a 0 + rho a lam h =
            (prefixSum a (m + 2) - a 0 + rho a lam h) +
              a (m + 2) := by
        rw [show 1 + (m + 1) + 1 = (m + 2) + 1 by omega, prefixSum_succ a (m + 2)]
        ring
      linarith

/-- The start of the fallback stage `h + k - 1` lies to the left of
the sum of the starts of stages `h` and `k`. -/
private theorem prevStageStart_add_le
    {t : ℕ}
    {a : ℕ → ℝ}
    {lam : ℝ}
    (ha_desc : ∀ ⦃i j : ℕ⦄, i ≤ j → j < t → a j ≤ a i)
    (hlam_le_a0 : lam ≤ a 0)
    {h k : ℕ}
    (h1 : 1 ≤ h)
    (k1 : 1 ≤ k)
    (hkt : h + k ≤ t) :
    prefixSum a (h + k - 1) - lam ≤
      (prefixSum a h - lam) + (prefixSum a k - lam) := by
  -- Compare the shifted tail of length `k - 1` with the initial block of the same length.
  have htail :
      prefixSum a (h + k - 1) - prefixSum a h ≤
        prefixSum a k - a 0 := by
    have hadd : h + (k - 1) = h + k - 1 := by
      omega
    have hkcancel : k - 1 + 1 = k := by
      omega
    simpa [hadd, hkcancel] using
      (prefixSum_tail_le_shifted (t := t) (a := a) (h := h) (k := k - 1) ha_desc h1
        (by omega))
  linarith

/-- Adding a full `ρ₁` of slack still keeps the stage start `h + k`
below the sum of the two stage cutpoints. -/
theorem stageStart_add_rho1_le
    {t : ℕ}
    {a : ℕ → ℝ}
    {lam : ℝ}
    (ha_desc : ∀ ⦃i j : ℕ⦄, i ≤ j → j < t → a j ≤ a i)
    {h k : ℕ}
    (h1 : 1 ≤ h)
    (k1 : 1 ≤ k)
    (hkt : h + k ≤ t) :
    prefixSum a (h + k) - lam + rho a lam 1 ≤
      (prefixSum a h - lam + rho a lam h) +
        (prefixSum a k - lam + rho a lam k) := by
  have htail :
      prefixSum a (h + k) - prefixSum a h + rho a lam 1 ≤
        prefixSum a (k + 1) - a 0 + rho a lam h :=
    tail_add_rho1_le_shiftedPrefix
      (t := t) (a := a) (lam := lam) ha_desc h1 k1 hkt
  have hρ_lower : a k - (a 0 - lam) ≤ rho a lam k := by
    -- The stage-`k` correction dominates the raw shifted weight by definition.
    simpa [rho] using
      (le_max_right (0 : ℝ) (a k - (a 0 - lam)))
  -- Rewrite the shifted prefix endpoint and absorb the remaining scalar term into `ρ_k`.
  rw [prefixSum_succ a k] at htail
  linarith

/-- If a point lies past stage `s` but still before the next endpoint of
stage `h`, then the monotonicity of the partial sums forces `s ≤ h`. -/
private theorem stageIndex_le_of_stageBounds
    {t : ℕ}
    {a : ℕ → ℝ}
    (ha_nonneg : ∀ ⦃k : ℕ⦄, k < t → 0 ≤ a k)
    {s h : ℕ}
    (hs : s < t)
    (hh : h < t)
    {lam z : ℝ}
    (hs_lower : prefixSum a s - lam < z)
    (hh_upper : z ≤ prefixSum a (h + 1) - lam) :
    s ≤ h := by
  -- A later stage endpoint cannot lie to the left of an earlier stage start.
  by_contra hsh
  have hhs : h < s := lt_of_not_ge hsh
  have hμ : prefixSum a (h + 1) ≤ prefixSum a s :=
    prefixSum_le_of_le ha_nonneg (Nat.succ_le_of_lt hhs) hs.le
  have hz_le : z ≤ prefixSum a s - lam := by
    linarith
  exact not_lt_of_ge hz_le hs_lower

/-- Once the evaluation point has reached the actual stage `h`, every
earlier positive-stage support line lies below the stage-`h` support line. -/
private theorem supportLine_le_of_stage_le
    {t : ℕ}
    {a : ℕ → ℝ}
    {lam : ℝ}
    (ha_desc : ∀ ⦃i j : ℕ⦄, i ≤ j → j < t → a j ≤ a i)
    (hrho1_pos : 0 < rho a lam 1)
    {s h : ℕ}
    (hs1 : 1 ≤ s)
    (hsh : s ≤ h)
    (hh : h < t)
    {z : ℝ}
    (hh_lower : prefixSum a h - lam < z) :
    (s : ℝ) -
        max 0
            ((prefixSum a s - lam + rho a lam s) - z) /
          rho a lam 1 ≤
      (h : ℝ) -
        max 0
            ((prefixSum a h - lam + rho a lam h) - z) /
          rho a lam 1 := by
  rcases Nat.eq_or_lt_of_le hsh with rfl | hlt
  · -- When the requested stage is the actual stage, the support lines coincide.
    exact le_rfl
  · -- Otherwise the later-stage support line still stays above the earlier stage index.
    have h1 : 1 ≤ h := le_trans hs1 hsh
    have hleft_div_nonneg :
        0 ≤
          max 0
              ((prefixSum a s - lam + rho a lam s) - z) /
            rho a lam 1 := by
      exact div_nonneg (le_max_left _ _) hrho1_pos.le
    have hleft_le :
        (s : ℝ) -
            max 0
                ((prefixSum a s - lam + rho a lam s) - z) /
              rho a lam 1 ≤
          s := by
      linarith
    have hrhoh_le :
        rho a lam h ≤ rho a lam 1 := by
      exact rho_antitone (t := t) (a := a) (lam := lam) ha_desc h1 hh
    have hraw_le_rhoh :
        (prefixSum a h - lam + rho a lam h) - z ≤
          rho a lam h := by
      linarith
    have hmax_le_rho1 :
        max 0
            ((prefixSum a h - lam + rho a lam h) - z) ≤
          rho a lam 1 := by
      refine le_trans ?_ hrhoh_le
      exact max_le_iff.mpr ⟨rho_nonneg a lam h, hraw_le_rhoh⟩
    have hfrac_le_one :
        max 0
            ((prefixSum a h - lam + rho a lam h) - z) /
          rho a lam 1 ≤
        1 := by
      have hbound :
          max 0
              ((prefixSum a h - lam + rho a lam h) - z) ≤
            (1 : ℝ) * rho a lam 1 := by
        simpa using hmax_le_rho1
      simpa using (div_le_iff₀ hrho1_pos).2 hbound
    have hs_gap : (s : ℝ) + 1 ≤ h := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    have hright_ge :
        (s : ℝ) ≤
          (h : ℝ) -
            max 0
                ((prefixSum a h - lam + rho a lam h) - z) /
              rho a lam 1 := by
      linarith
    exact le_trans hleft_le hright_ge

/-- Every nonzero point of `[0,b]` admits a stage representation of the
form `h - max(0, q_h - z) / ρ₁` that matches the exact value of `g`. -/
theorem exists_stage_representation
    {t : ℕ}
    {a : ℕ → ℝ}
    {b : ℝ}
    (ht0 : 0 < t)
    (ha_nonneg : ∀ ⦃k : ℕ⦄, k < t → 0 ≤ a k)
    (ha_desc : ∀ ⦃i j : ℕ⦄, i ≤ j → j < t → a j ≤ a i)
    (hlam_le_a0 : coverExcess a t b ≤ a 0)
    (hcover_sum : b < prefixSum a t)
    (hrho1_pos : 0 < rho a (coverExcess a t b) 1)
    {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) b)
    (hz0 : z ≠ 0) :
    ∃ h, h < t ∧
      prefixSum a h - coverExcess a t b < z ∧
      z ≤ prefixSum a (h + 1) - coverExcess a t b ∧
      liftingFunction t (prefixSum a)
          (rho a (coverExcess a t b))
          (coverExcess a t b) z =
        (h : ℝ) -
          max 0
              ((prefixSum a h - coverExcess a t b +
                    rho a (coverExcess a t b) h) -
                  z) /
            rho a (coverExcess a t b) 1 := by
  let μ := prefixSum a
  let lam := coverExcess a t b
  let ρ := rho a lam
  have hz_pos : 0 < z := by
    have hz_nonneg : 0 ≤ z := hz.1
    exact lt_of_le_of_ne hz_nonneg (Ne.symm hz0)
  have hpiece :
      z ∈ flatPiece μ ρ lam 0 ∨
        ∃ h, 1 ≤ h ∧ h < t ∧ (z ∈ affinePiece μ ρ lam h ∨ z ∈ flatPiece μ ρ lam h) :=
    mem_piece_of_Ioc (t := t) (a := a) (b := b) ht0 hcover_sum hz_pos hz.2
  rcases hpiece with hzF0 | hpos
  · have hg0 :
        liftingFunction t μ ρ lam z = (0 : ℝ) := by
      simpa [μ, lam, ρ] using
        (liftingFunction_eq_of_mem_flatPiece
          (t := t) (a := a) (lam := lam) (h := 0) ha_nonneg hlam_le_a0 ht0 hz0 hzF0)
    have hlower : μ 0 - lam < z := by
      have hlam_pos : 0 < lam := by
        dsimp [lam, coverExcess]
        linarith
      simpa [μ] using (show -lam < z by linarith)
    have hdeficit_lt :
        (μ 0 - lam + ρ 0) - z < 0 := by
      linarith [hzF0.1]
    have hdeficit_eq :
        max 0 ((μ 0 - lam + ρ 0) - z) = 0 := by
      simp [hdeficit_lt.le]
    refine ⟨0, ht0, ?_, ?_, ?_⟩
    · simpa [μ, lam] using hlower
    · simpa [μ, lam, ρ] using hzF0.2
    · simpa [μ, lam, ρ] using
        (calc
          liftingFunction t μ ρ lam z = (0 : ℝ) := hg0
          _ = (0 : ℝ) - max 0 ((μ 0 - lam + ρ 0) - z) / ρ 1 := by
            simp [hdeficit_eq])
  · rcases hpos with ⟨h, h1, hh, hzpiece⟩
    rcases hzpiece with hzS | hzF
    · have hcut_le :
          μ h - lam + ρ h ≤ μ (h + 1) - lam := by
        have hμsucc : μ (h + 1) = μ h + a h := by
          simpa [μ] using prefixSum_succ a h
        rw [hμsucc]
        linarith [rho_le_weight (t := t) (a := a) (lam := lam) ha_nonneg hlam_le_a0 hh]
      have hgS :
          liftingFunction t μ ρ lam z =
            (h : ℝ) - (μ h - lam + ρ h - z) / ρ 1 := by
        simpa [μ, lam, ρ] using
          (liftingFunction_eq_of_mem_affinePiece
            (t := t) (a := a) (lam := lam) (h := h)
            ha_nonneg ha_desc hlam_le_a0 h1 hh hrho1_pos hz0 hzS)
      have hdeficit_nonneg : 0 ≤ (μ h - lam + ρ h) - z := by
        linarith [hzS.2]
      refine ⟨h, hh, ?_, ?_, ?_⟩
      · simpa [μ, lam] using hzS.1
      · simpa [μ, lam] using le_trans hzS.2 hcut_le
      -- On an `S_h` piece the active deficit is nonnegative, so the support-line form is exact.
      · simpa [μ, lam, ρ] using
          (calc
            liftingFunction t μ ρ lam z = (h : ℝ) - (μ h - lam + ρ h - z) / ρ 1 := hgS
            _ = (h : ℝ) - max 0 ((μ h - lam + ρ h) - z) / ρ 1 := by
              rw [max_eq_right hdeficit_nonneg])
    · have hgF :
          liftingFunction t μ ρ lam z = (h : ℝ) := by
        simpa [μ, lam, ρ] using
          (liftingFunction_eq_of_mem_flatPiece
            (t := t) (a := a) (lam := lam) (h := h) ha_nonneg hlam_le_a0 hh hz0 hzF)
      have hlower : μ h - lam < z := by
        linarith [hzF.1, rho_nonneg a lam h]
      have hdeficit_lt : (μ h - lam + ρ h) - z < 0 := by
        linarith [hzF.1]
      have hdeficit_eq :
          max 0 ((μ h - lam + ρ h) - z) = 0 := by
        simp [hdeficit_lt.le]
      refine ⟨h, hh, ?_, ?_, ?_⟩
      · simpa [μ, lam] using hlower
      · simpa [μ, lam] using hzF.2
      -- On an `F_h` piece the deficit vanishes, so the support-line form collapses to the stage value.
      · simpa [μ, lam, ρ] using
          (calc
            liftingFunction t μ ρ lam z = (h : ℝ) := hgF
            _ = (h : ℝ) - max 0 ((μ h - lam + ρ h) - z) / ρ 1 := by
              simp [hdeficit_eq])

/-- Every positive stage provides a valid lower support line for `g`
once the evaluation point has moved past that stage start. -/
theorem stageSupport_le_liftingFunction
    {t : ℕ}
    {a : ℕ → ℝ}
    {b : ℝ}
    (ht0 : 0 < t)
    (ha_nonneg : ∀ ⦃k : ℕ⦄, k < t → 0 ≤ a k)
    (ha_desc : ∀ ⦃i j : ℕ⦄, i ≤ j → j < t → a j ≤ a i)
    (hlam_le_a0 : coverExcess a t b ≤ a 0)
    (hcover_sum : b < prefixSum a t)
    (hrho1_pos : 0 < rho a (coverExcess a t b) 1)
    {s : ℕ}
    (hs1 : 1 ≤ s)
    (hs : s < t)
    {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) b)
    (hstart : prefixSum a s - coverExcess a t b < z) :
    (s : ℝ) -
        max 0
            ((prefixSum a s - coverExcess a t b +
                  rho a (coverExcess a t b) s) -
                z) /
          rho a (coverExcess a t b) 1 ≤
      liftingFunction t (prefixSum a)
        (rho a (coverExcess a t b))
        (coverExcess a t b) z := by
  let μ := prefixSum a
  let lam := coverExcess a t b
  let ρ := rho a lam
  have hμ1_le : μ 1 ≤ μ s :=
    prefixSum_le_of_le ha_nonneg hs1 hs.le
  have hstage_nonneg : 0 ≤ μ s - lam := by
    have hbase : 0 ≤ μ 1 - lam := by
      simpa [μ, lam] using sub_nonneg.mpr hlam_le_a0
    linarith
  have hz0 : z ≠ 0 := by
    -- The requested support stage starts at a nonnegative point, so `z = 0` cannot satisfy `hstart`.
    intro hz0
    have : ¬ μ s - lam < z := by
      simpa [hz0] using not_lt_of_ge hstage_nonneg
    exact this hstart
  -- Compare the support line with that of the active stage.
  rcases
      exists_stage_representation
        (t := t) (a := a) (b := b) ht0 ha_nonneg ha_desc hlam_le_a0 hcover_sum hrho1_pos hz hz0 with
    ⟨h, hh, hh_lower, hh_upper, hg⟩
  have hsh : s ≤ h :=
    stageIndex_le_of_stageBounds
      (t := t) (a := a) ha_nonneg hs hh hstart hh_upper
  have hsupport :
      (s : ℝ) -
          max 0 (((μ s - lam + ρ s) - z)) / ρ 1 ≤
        (h : ℝ) -
          max 0 (((μ h - lam + ρ h) - z)) / ρ 1 :=
    supportLine_le_of_stage_le
      (t := t) (a := a) (lam := lam) ha_desc hrho1_pos hs1 hsh hh hh_lower
  -- The exact stage formula identifies the later support line with the actual value of `g z`.
  calc
    (s : ℝ) - max 0 (((μ s - lam + ρ s) - z)) / ρ 1
        ≤ (h : ℝ) - max 0 (((μ h - lam + ρ h) - z)) / ρ 1 := hsupport
    _ = liftingFunction t μ ρ lam z := by simpa [μ, lam, ρ] using hg.symm

/-- Two positive active stages cannot add past the cover length once
their stage starts already lie below a point of `[0,b]`. -/
private theorem positiveStageIndexSum_le_t
    {t : ℕ}
    {a : ℕ → ℝ}
    {b lam u v : ℝ}
    (ha_nonneg : ∀ ⦃k : ℕ⦄, k < t → 0 ≤ a k)
    (ha_desc : ∀ ⦃i j : ℕ⦄, i ≤ j → j < t → a j ≤ a i)
    {h k : ℕ}
    (h1 : 1 ≤ h)
    (k1 : 1 ≤ k)
    (hh : h < t)
    (hk : k < t)
    (hcover : prefixSum a t - lam = b)
    (huv : u + v ∈ Set.Icc (0 : ℝ) b)
    (hu_lower : prefixSum a h - lam < u)
    (hv_lower : prefixSum a k - lam < v)
    (hmu1_lam_pos : 0 < prefixSum a 1 - lam) :
    h + k ≤ t := by
  by_contra hkt
  have htt : t < h + k := lt_of_not_ge hkt
  -- Compare the tail beyond stage `h` with the initial block of the same length.
  have htail :
      prefixSum a t - prefixSum a h ≤
        prefixSum a (t - h + 1) - a 0 := by
    have hshift : h + (t - h) ≤ t := by
      omega
    simpa [Nat.add_sub_of_le hh.le, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (prefixSum_tail_le_shifted
        (t := t) (a := a) (h := h) (k := t - h) ha_desc h1 hshift)
  have hprefix :
      prefixSum a (t - h + 1) ≤ prefixSum a k := by
    refine prefixSum_le_of_le (t := t) (a := a) ha_nonneg ?_ hk.le
    omega
  have hsum :
      prefixSum a t + prefixSum a 1 ≤
        prefixSum a h + prefixSum a k := by
    have hμ1 : prefixSum a 1 = a 0 := by
      simp [prefixSum]
    rw [hμ1]
    linarith
  -- The stage-start hypotheses then force `u + v` strictly above `b`, contradicting `huv`.
  have hsum_lt :
      prefixSum a t + prefixSum a 1 - 2 * lam < u + v := by
    linarith
  have hb1_lt : b + (prefixSum a 1 - lam) < u + v := by
    linarith [hcover, hsum_lt]
  have hb_lt : b < u + v := by
    linarith
  linarith [huv.2, hb_lt]

/-- Every stage cutpoint lies to the left of the next stage start. -/
theorem stageCutpoint_le_nextStageStart
    {t : ℕ}
    {a : ℕ → ℝ}
    {lam : ℝ}
    (ha_nonneg : ∀ ⦃k : ℕ⦄, k < t → 0 ≤ a k)
    (hlam_le_a0 : lam ≤ a 0)
    {s : ℕ}
    (hs : s < t) :
    prefixSum a s - lam + rho a lam s ≤
      prefixSum a (s + 1) - lam := by
  -- Rewrite the next stage start and absorb the cutpoint correction into the stage weight.
  rw [prefixSum_succ a s]
  linarith [rho_le_weight (t := t) (a := a) (lam := lam) ha_nonneg hlam_le_a0 hs]

/-- Let `a₀ ≥ ⋯ ≥ a_{t-1} > 0` be ordered cover weights with `1 < t`, let
`μ_h = a₀ + ⋯ + a_{h-1}`, let `λ = μ_t - b`, and let `ρ_h = max (0, a_h - (a₀ - λ))`.
If the prefix cover is minimal and `μ₁ - λ ≥ ρ₁ > 0`, the GNS auxiliary lifting function
is superadditive on `[0, b]`. -/
theorem liftingFunction_superadditive_on_Icc
    (t : ℕ)
    (a : ℕ → ℝ)
    (b : ℝ)
    (ht : 1 < t)
    (ha_pos : ∀ ⦃h : ℕ⦄, h < t → 0 < a h)
    (ha_desc : ∀ ⦃i j : ℕ⦄, i ≤ j → j < t → a j ≤ a i)
    (hcover_drop_last : prefixSum a t - a (t - 1) ≤ b)
    (hcover_sum : b < prefixSum a t)
    (hmu1 :
      prefixSum a 1 - coverExcess a t b ≥
        rho a (coverExcess a t b) 1)
    (hrho1_pos : 0 < rho a (coverExcess a t b) 1) :
    let μ := prefixSum a
    let lam := coverExcess a t b
    let ρ := rho a lam
    is_superadditive_on_Icc (liftingFunction t μ ρ lam) b := by
  dsimp
  let μ := prefixSum a
  let lam := coverExcess a t b
  let ρ := rho a lam
  have ht0 : 0 < t := by
    omega
  have ha_nonneg : ∀ ⦃h : ℕ⦄, h < t → 0 ≤ a h := by
    intro h hh
    exact (ha_pos hh).le
  have hmu1' : μ 1 - lam ≥ ρ 1 := by
    simpa [μ, lam, ρ] using hmu1
  have hlam_le_a0 : lam ≤ a 0 := by
    -- The first-stage side condition forces the excess to sit below the largest cover weight.
    have : 0 < μ 1 - lam := lt_of_lt_of_le hrho1_pos hmu1'
    simpa [μ, lam] using this.le
  have hcover : μ t - lam = b := by
    dsimp [μ, lam, coverExcess]
    ring
  have hlam_pos : 0 < lam := by
    dsimp [lam, coverExcess]
    linarith
  have hρ0 : ρ 0 = lam := by
    simp [ρ, rho, hlam_pos.le]
  have hmu1_lam_pos : 0 < μ 1 - lam := by
    exact lt_of_lt_of_le hrho1_pos hmu1'
  intro u v hu hv huv
  by_cases hu0 : u = 0
  · -- The origin branch is immediate because `g 0 = 0`.
    simpa [hu0, liftingFunction_zero, add_comm, add_left_comm, add_assoc] using
      (le_rfl : liftingFunction t μ ρ lam v ≤ liftingFunction t μ ρ lam v)
  by_cases hv0 : v = 0
  · -- The symmetric origin branch is the same calculation with `u` and `v` swapped.
    simpa [hv0, liftingFunction_zero, add_comm, add_left_comm, add_assoc] using
      (le_rfl : liftingFunction t μ ρ lam u ≤ liftingFunction t μ ρ lam u)
  rcases
      exists_stage_representation
        (t := t) (a := a) (b := b) ht0 ha_nonneg ha_desc hlam_le_a0 hcover_sum hrho1_pos hu hu0 with
    ⟨h, hh, hlower, hupper, hgu⟩
  rcases
      exists_stage_representation
        (t := t) (a := a) (b := b) ht0 ha_nonneg ha_desc hlam_le_a0 hcover_sum hrho1_pos hv hv0 with
    ⟨k, hk, klower, kupper, hgv⟩
  by_cases h0 : h = 0
  · subst h
    have hdeficit_eq : max 0 ((μ 0 - lam + ρ 0) - u) = 0 := by
      have hraw_nonpos : (μ 0 - lam + ρ 0) - u ≤ 0 := by
        simp [μ, hρ0]
        linarith [hu.1]
      exact max_eq_left hraw_nonpos
    have hgu_zero : liftingFunction t μ ρ lam u = 0 := by
      -- Stage `0` has cutpoint `q₀ = 0`, so the exact representation collapses to `g u = 0`.
      have hgu' :
          liftingFunction t μ ρ lam u =
            (0 : ℝ) - max 0 ((μ 0 - lam + ρ 0) - u) / ρ 1 := by
        simpa [μ, lam, ρ] using hgu
      calc
        liftingFunction t μ ρ lam u
            = (0 : ℝ) - max 0 ((μ 0 - lam + ρ 0) - u) / ρ 1 := hgu'
        _ = 0 := by simp [hdeficit_eq]
    by_cases k0 : k = 0
    · subst k
      have hdeficit_eq' : max 0 ((μ 0 - lam + ρ 0) - v) = 0 := by
        have hraw_nonpos : (μ 0 - lam + ρ 0) - v ≤ 0 := by
          simp [μ, hρ0]
          linarith [hv.1]
        exact max_eq_left hraw_nonpos
      have hgv_zero : liftingFunction t μ ρ lam v = 0 := by
        -- When both active stages are `0`, superadditivity reduces to nonnegativity at `u + v`.
        have hgv' :
            liftingFunction t μ ρ lam v =
              (0 : ℝ) - max 0 ((μ 0 - lam + ρ 0) - v) / ρ 1 := by
          simpa [μ, lam, ρ] using hgv
        calc
          liftingFunction t μ ρ lam v
              = (0 : ℝ) - max 0 ((μ 0 - lam + ρ 0) - v) / ρ 1 := hgv'
          _ = 0 := by simp [hdeficit_eq']
      have hsum_nonneg :
          0 ≤ liftingFunction t μ ρ lam (u + v) :=
        liftingFunction_nonneg (t := t) (μ := μ) (ρ := ρ) (lam := lam) (z := u + v)
      linarith
    · have hk1 : 1 ≤ k := by
        omega
      have hstart_sum : μ k - lam < u + v := by
        linarith [klower, hu.1]
      have hsupport :
          (k : ℝ) - max 0 ((μ k - lam + ρ k - (u + v))) / ρ 1 ≤
            liftingFunction t μ ρ lam (u + v) := by
        -- Evaluate the stage-`k` support line at the larger point `u + v`.
        simpa [μ, lam, ρ] using
          (stageSupport_le_liftingFunction
            (t := t) (a := a) (b := b) ht0 ha_nonneg ha_desc hlam_le_a0 hcover_sum hrho1_pos
            (s := k) hk1 hk huv hstart_sum)
      have hmax_monotone :
          max 0 (μ k - lam + ρ k - (u + v)) ≤
            max 0 (μ k - lam + ρ k - v) := by
        refine max_le_max le_rfl ?_
        linarith [hu.1]
      have hdiv_monotone :
          max 0 (μ k - lam + ρ k - (u + v)) / ρ 1 ≤
            max 0 (μ k - lam + ρ k - v) / ρ 1 := by
        exact div_le_div_of_nonneg_right hmax_monotone hrho1_pos.le
      have hline :
          liftingFunction t μ ρ lam v ≤
            (k : ℝ) - max 0 (μ k - lam + ρ k - (u + v)) / ρ 1 := by
        linarith [hgv, hdiv_monotone]
      linarith [hgu_zero, hline, hsupport]
  by_cases k0 : k = 0
  · subst k
    have hdeficit_eq : max 0 ((μ 0 - lam + ρ 0) - v) = 0 := by
      have hraw_nonpos : (μ 0 - lam + ρ 0) - v ≤ 0 := by
        simp [μ, hρ0]
        linarith [hv.1]
      exact max_eq_left hraw_nonpos
    have hgv_zero : liftingFunction t μ ρ lam v = 0 := by
      -- This is the symmetric stage-`0` collapse for the second summand.
      have hgv' :
          liftingFunction t μ ρ lam v =
            (0 : ℝ) - max 0 ((μ 0 - lam + ρ 0) - v) / ρ 1 := by
        simpa [μ, lam, ρ] using hgv
      calc
        liftingFunction t μ ρ lam v
            = (0 : ℝ) - max 0 ((μ 0 - lam + ρ 0) - v) / ρ 1 := hgv'
        _ = 0 := by simp [hdeficit_eq]
    have h1 : 1 ≤ h := by
      omega
    have hstart_sum : μ h - lam < u + v := by
      linarith [hlower, hv.1]
    have hsupport :
        (h : ℝ) - max 0 ((μ h - lam + ρ h - (u + v))) / ρ 1 ≤
          liftingFunction t μ ρ lam (u + v) := by
      -- The same monotonicity argument now uses the positive stage of `u`.
      simpa [μ, lam, ρ] using
        (stageSupport_le_liftingFunction
          (t := t) (a := a) (b := b) ht0 ha_nonneg ha_desc hlam_le_a0 hcover_sum hrho1_pos
          (s := h) h1 hh huv hstart_sum)
    have hmax_monotone :
        max 0 (μ h - lam + ρ h - (u + v)) ≤
          max 0 (μ h - lam + ρ h - u) := by
      refine max_le_max le_rfl ?_
      linarith [hv.1]
    have hdiv_monotone :
        max 0 (μ h - lam + ρ h - (u + v)) / ρ 1 ≤
          max 0 (μ h - lam + ρ h - u) / ρ 1 := by
      exact div_le_div_of_nonneg_right hmax_monotone hrho1_pos.le
    have hline :
        liftingFunction t μ ρ lam u ≤
          (h : ℝ) - max 0 (μ h - lam + ρ h - (u + v)) / ρ 1 := by
      linarith [hgu, hdiv_monotone]
    linarith [hgv_zero, hline, hsupport]
  have h1 : 1 ≤ h := by
    omega
  have k1 : 1 ≤ k := by
    omega
  let q : ℕ → ℝ := fun i ↦ μ i - lam + ρ i
  let A : ℝ := max 0 (q h - u)
  let B : ℝ := max 0 (q k - v)
  have hqhu : q h - u ≤ A := by
    dsimp [A]
    exact le_max_right 0 (q h - u)
  have hqkv : q k - v ≤ B := by
    dsimp [B]
    exact le_max_right 0 (q k - v)
  have hAB_nonneg : 0 ≤ A + B := by
    dsimp [A, B]
    exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  have hsumIndex : h + k ≤ t :=
    positiveStageIndexSum_le_t
      (t := t) (a := a) (b := b) (lam := lam) (u := u) (v := v)
      ha_nonneg ha_desc h1 k1 hh hk hcover huv hlower klower hmu1_lam_pos
  have hsum_formula :
      liftingFunction t μ ρ lam u + liftingFunction t μ ρ lam v =
        ((h + k : ℕ) : ℝ) - (A + B) / ρ 1 := by
    -- Combine the two exact active-stage formulas into one common-deficit expression.
    rw [Nat.cast_add]
    have hadd_div : A / ρ 1 + B / ρ 1 = (A + B) / ρ 1 := by
      rw [add_div]
    linarith [hgu, hgv, hadd_div]
  by_cases hAB : A + B < ρ 1
  · have hstageSlack :
        μ (h + k) - lam + ρ 1 ≤ u + v + (A + B) := by
      have hstage :
          μ (h + k) - lam + ρ 1 ≤ q h + q k := by
        simpa only [q] using
          (stageStart_add_rho1_le
            (t := t) (a := a) (lam := lam) ha_desc h1 k1 hsumIndex)
      have hqh : q h ≤ u + A := by
        linarith
      have hqk : q k ≤ v + B := by
        linarith
      linarith
    have hstart_sum : μ (h + k) - lam < u + v := by
      -- In the low-deficit branch the full `ρ₁` slack forces the next stage start below `u + v`.
      linarith
    have hstage_lt : h + k < t := by
      by_contra hnot
      have heq : h + k = t := by
        omega
      have hb_lt : b < u + v := by
        have hstage_t : b + ρ 1 ≤ u + v + (A + B) := by
          simpa [heq, hcover] using hstageSlack
        linarith
      linarith [huv.2, hb_lt]
    have hcut :
        q (h + k) - (u + v) ≤ A + B := by
      have hcut' :
          q (h + k) ≤ q h + q k := by
        simpa only [q] using
          (stageCutpoint_add_le
            (t := t) (a := a) (lam := lam) ha_desc h1 k1 hstage_lt)
      linarith
    have hmax_le :
        max 0 (q (h + k) - (u + v)) ≤ A + B := by
      exact max_le_iff.mpr ⟨hAB_nonneg, hcut⟩
    have hdiv :
        max 0 (q (h + k) - (u + v)) / ρ 1 ≤ (A + B) / ρ 1 := by
      exact div_le_div_of_nonneg_right hmax_le hrho1_pos.le
    have hline :
        liftingFunction t μ ρ lam u + liftingFunction t μ ρ lam v ≤
          ((h + k : ℕ) : ℝ) - max 0 (q (h + k) - (u + v)) / ρ 1 := by
      linarith
    have hsupport :
        ((h + k : ℕ) : ℝ) - max 0 (q (h + k) - (u + v)) / ρ 1 ≤
          liftingFunction t μ ρ lam (u + v) := by
      -- Feed the chosen stage `h + k` into the support-envelope API.
      simpa [q, μ, lam, ρ] using
        (stageSupport_le_liftingFunction
          (t := t) (a := a) (b := b) ht0 ha_nonneg ha_desc hlam_le_a0 hcover_sum hrho1_pos
          (s := h + k) (by omega) hstage_lt huv hstart_sum)
    exact le_trans hline hsupport
  · have hAB_ge : ρ 1 ≤ A + B := by
      exact le_of_not_gt hAB
    have hs1 : 1 ≤ h + k - 1 := by
      omega
    have hs : h + k - 1 < t := by
      omega
    have hstart_prev : μ (h + k - 1) - lam < u + v := by
      -- The fallback stage start stays below `u + v` by the previous-stage start estimate.
      have hprev :
          μ (h + k - 1) - lam ≤ (μ h - lam) + (μ k - lam) := by
        exact prevStageStart_add_le
          (t := t) (a := a) (lam := lam) ha_desc hlam_le_a0 h1 k1 hsumIndex
      linarith
    have hbridge :
        q (h + k - 1) ≤ μ (h + k) - lam := by
      have hbridge_raw :
          μ (h + k - 1) - lam + ρ (h + k - 1) ≤ μ ((h + k - 1) + 1) - lam := by
        simpa [μ, lam, ρ] using
          (stageCutpoint_le_nextStageStart
            (t := t) (a := a) (lam := lam) ha_nonneg hlam_le_a0 (s := h + k - 1) hs)
      have hstep : (h + k - 1) + 1 = h + k := by
        omega
      simpa [q, hstep] using hbridge_raw
    have hstageSlack :
        q (h + k - 1) + ρ 1 ≤ u + v + (A + B) := by
      have hstage :
          μ (h + k) - lam + ρ 1 ≤ q h + q k := by
        simpa only [q] using
          (stageStart_add_rho1_le
            (t := t) (a := a) (lam := lam) ha_desc h1 k1 hsumIndex)
      have hqh : q h ≤ u + A := by
        linarith
      have hqk : q k ≤ v + B := by
        linarith
      linarith
    have hraw :
        q (h + k - 1) - (u + v) ≤ A + B - ρ 1 := by
      linarith
    have hAB_sub_nonneg : 0 ≤ A + B - ρ 1 := by
      linarith
    have hmax_le :
        max 0 (q (h + k - 1) - (u + v)) ≤ A + B - ρ 1 := by
      exact max_le_iff.mpr ⟨hAB_sub_nonneg, hraw⟩
    have hdiv :
        max 0 (q (h + k - 1) - (u + v)) / ρ 1 ≤ (A + B - ρ 1) / ρ 1 := by
      exact div_le_div_of_nonneg_right hmax_le hrho1_pos.le
    have hsub_div : (A + B - ρ 1) / ρ 1 = (A + B) / ρ 1 - 1 := by
      have hρ1_ne : ρ 1 ≠ 0 := ne_of_gt hrho1_pos
      rw [sub_div]
      simp [hρ1_ne]
    have hs_cast : (((h + k - 1 : ℕ) : ℝ)) = ((h + k : ℕ) : ℝ) - 1 := by
      have hkpos : 1 ≤ h + k := by
        omega
      rw [Nat.cast_sub hkpos]
      norm_num
    have hline :
        liftingFunction t μ ρ lam u + liftingFunction t μ ρ lam v ≤
          ((h + k - 1 : ℕ) : ℝ) - max 0 (q (h + k - 1) - (u + v)) / ρ 1 := by
      -- The high-deficit branch spends one full unit of `ρ₁` and falls back to stage `h + k - 1`.
      linarith
    have hsupport :
        ((h + k - 1 : ℕ) : ℝ) - max 0 (q (h + k - 1) - (u + v)) / ρ 1 ≤
          liftingFunction t μ ρ lam (u + v) := by
      -- Feed the fallback stage into the support-envelope API.
      simpa [q, μ, lam, ρ] using
        (stageSupport_le_liftingFunction
          (t := t) (a := a) (b := b) ht0 ha_nonneg ha_desc hlam_le_a0 hcover_sum hrho1_pos
          (s := h + k - 1) hs1 hs huv hstart_prev)
    exact le_trans hline hsupport

end SequenceIndependentLifting.GNS
