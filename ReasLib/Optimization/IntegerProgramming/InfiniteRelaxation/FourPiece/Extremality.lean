/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.InfiniteRelaxation.FourPiece
import ReasLib.Analysis.Real.IntervalAffine
import ReasLib.Analysis.SpecialFunctions.PeriodicExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremality of the unshifted four-piece function

For `0 < t` and `2 / 3 + t ≤ f < 1`, the unshifted four-piece periodic function
is extreme for the scalar pure integer infinite relaxation at shift `f`.
If it is the midpoint of two valid functions, the components are minimal and
inherit its tight subadditivity equations. These equations force agreement on
each of the four affine intervals in `[0, 1]`. Periodicity extends the agreement
to all real arguments.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.5.
-/

@[expose] public section

namespace FourPiecePeriodic

/-- In the weak parameter range, two valid scalar functions with midpoint equal to the unshifted
four-piece function agree with it on the affine left cell `[0, 1 - f]`. -/
private theorem unshifted_midpointComponents_eqOn_leftCell
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1)
    {π₁ π₂ : ℝ → ℝ}
    (hπ₁ : pure_integer_valid_function_on_R f π₁)
    (hπ₂ : pure_integer_valid_function_on_R f π₂)
    (hmid : example_6_23_pi2 t f = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂) :
    Set.EqOn (example_6_23_pi2 t f) π₁ (Set.Icc (0 : ℝ) (pi2LeftBreakpoint t f)) ∧
      Set.EqOn (example_6_23_pi2 t f) π₂ (Set.Icc (0 : ℝ) (pi2LeftBreakpoint t f)) := by
  let α : ℝ := pi2LeftBreakpoint t f
  let π : ℝ → ℝ := example_6_23_pi2 t f
  have hα_pos : 0 < α := by
    dsimp [α, pi2LeftBreakpoint]
    linarith
  have hα_lt_one : α < 1 := by
    dsimp [α]
    linarith
  have hhalf_pos : 0 < α / 2 := by
    linarith
  have hπ : pure_integer_minimal_valid_function_on_R f π := unshifted_isMinimal ht hft hf
  rcases midpointComponentsAreMinimalValidFunctionOnR hπ hπ₁ hπ₂ hmid with
    ⟨hπ₁_min, hπ₂_min⟩
  rcases pureIntegerMinimalValidFunctionOnR_periodicEndpoints hπ₁_min with
    ⟨_, hπ₁_zero, _, hπ₁_alpha, hπ₁_bdd⟩
  rcases pureIntegerMinimalValidFunctionOnR_periodicEndpoints hπ₂_min with
    ⟨_, hπ₂_zero, _, hπ₂_alpha, hπ₂_bdd⟩
  let hadd_transfer := scalarMidpointAdditivityTransfer hπ hπ₁ hπ₂ hmid
  have hπ_add :
      ∀ ⦃x y : ℝ⦄, x ∈ Set.Icc (0 : ℝ) (α / 2) → y ∈ Set.Icc (0 : ℝ) (α / 2) →
        π x + π y = π (x + y) := by
    intro x y hx hy
    have hx_lt_one : x < 1 := by
      linarith [hx.2, hα_lt_one]
    have hy_lt_one : y < 1 := by
      linarith [hy.2, hα_lt_one]
    have hx_le_alpha : x ≤ α := by
      linarith [hx.2]
    have hy_le_alpha : y ≤ α := by
      linarith [hy.2]
    have hxy_nonneg : 0 ≤ x + y := add_nonneg hx.1 hy.1
    have hxy_lt_one : x + y < 1 := by
      linarith [hx.2, hy.2, hα_lt_one]
    have hxy_le_alpha : x + y ≤ α := by
      linarith [hx.2, hy.2]
    -- On this left rectangle all three source values use the common affine branch `u ↦ u / (1-f)`.
    dsimp [π]
    rw [example_6_23_pi2_eq_on_leftCell ht hft hf
      (show x ∈ Set.Icc (0 : ℝ) α by simpa [α] using ⟨hx.1, hx_le_alpha⟩)]
    rw [example_6_23_pi2_eq_on_leftCell ht hft hf
      (show y ∈ Set.Icc (0 : ℝ) α by simpa [α] using ⟨hy.1, hy_le_alpha⟩)]
    rw [example_6_23_pi2_eq_on_leftCell ht hft hf
      (show x + y ∈ Set.Icc (0 : ℝ) α by simpa [α] using ⟨hxy_nonneg, hxy_le_alpha⟩)]
    have hα_ne : α ≠ 0 := by
      linarith
    field_simp [hα_ne]
  have hπ₁_add :
      ∀ ⦃x y : ℝ⦄, x ∈ Set.Icc (0 : ℝ) (α / 2) → y ∈ Set.Icc (0 : ℝ) (α / 2) →
        π₁ x + π₁ y = π₁ (x + y) := by
    intro x y hx hy
    exact (hadd_transfer (hπ_add hx hy)).1
  have hπ₂_add :
      ∀ ⦃x y : ℝ⦄, x ∈ Set.Icc (0 : ℝ) (α / 2) → y ∈ Set.Icc (0 : ℝ) (α / 2) →
        π₂ x + π₂ y = π₂ (x + y) := by
    intro x y hx hy
    exact (hadd_transfer (hπ_add hx hy)).2
  rcases interval_lemma_affine_with_common_slope hπ₁_bdd hhalf_pos hhalf_pos
      (by
        intro x y hx hy
        exact hπ₁_add hx hy) with
    ⟨c₁, _gA₁, _gB₁, gAB₁, _hgA₁, _hgAeq₁, _hgB₁, _hgBeq₁, hgAB₁, hgABeq₁⟩
  rcases interval_lemma_affine_with_common_slope hπ₂_bdd hhalf_pos hhalf_pos
      (by
        intro x y hx hy
        exact hπ₂_add hx hy) with
    ⟨c₂, _gA₂, _gB₂, gAB₂, _hgA₂, _hgAeq₂, _hgB₂, _hgBeq₂, hgAB₂, hgABeq₂⟩
  have hsum_half : α / 2 + α / 2 = α := by
    ring
  have hπ₁_affine_owner :
      ∃ g : ℝ →ᵃ[ℝ] ℝ,
        g.linear = (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight c₁ ∧
          Set.EqOn π₁ g (Set.Icc (0 : ℝ) α) := by
    refine ⟨gAB₁, hgAB₁, ?_⟩
    simpa [hsum_half] using hgABeq₁
  have hπ₂_affine_owner :
      ∃ g : ℝ →ᵃ[ℝ] ℝ,
        g.linear = (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight c₂ ∧
          Set.EqOn π₂ g (Set.Icc (0 : ℝ) α) := by
    refine ⟨gAB₂, hgAB₂, ?_⟩
    simpa [hsum_half] using hgABeq₂
  have hπ₁_affine_intercept :
      ∃ d : ℝ, Set.EqOn π₁ (fun x ↦ c₁ * x + d) (Set.Icc (0 : ℝ) α) :=
    (exists_affineMap_eqOn_iff).1 hπ₁_affine_owner
  rcases hπ₁_affine_intercept with
    ⟨d₁, hd₁⟩
  have hπ₂_affine_intercept :
      ∃ d : ℝ, Set.EqOn π₂ (fun x ↦ c₂ * x + d) (Set.Icc (0 : ℝ) α) :=
    (exists_affineMap_eqOn_iff).1 hπ₂_affine_owner
  rcases hπ₂_affine_intercept with
    ⟨d₂, hd₂⟩
  have hd₁_zero : d₁ = 0 := by
    have h0 := hd₁ (by exact ⟨le_rfl, le_of_lt hα_pos⟩)
    rw [hπ₁_zero] at h0
    linarith
  have hd₂_zero : d₂ = 0 := by
    have h0 := hd₂ (by exact ⟨le_rfl, le_of_lt hα_pos⟩)
    rw [hπ₂_zero] at h0
    linarith
  have hc₁ : c₁ = 1 / α := by
    have hα_mem : α ∈ Set.Icc (0 : ℝ) α := by
      exact ⟨le_of_lt hα_pos, le_rfl⟩
    have hα_eq := hd₁ hα_mem
    rw [show π₁ α = 1 by simpa [α, pi2LeftBreakpoint] using hπ₁_alpha, hd₁_zero] at hα_eq
    have hα_ne : α ≠ 0 := by
      linarith
    apply (eq_div_iff hα_ne).2
    linarith
  have hc₂ : c₂ = 1 / α := by
    have hα_mem : α ∈ Set.Icc (0 : ℝ) α := by
      exact ⟨le_of_lt hα_pos, le_rfl⟩
    have hα_eq := hd₂ hα_mem
    rw [show π₂ α = 1 by simpa [α, pi2LeftBreakpoint] using hπ₂_alpha, hd₂_zero] at hα_eq
    have hα_ne : α ≠ 0 := by
      linarith
    apply (eq_div_iff hα_ne).2
    linarith
  constructor
  · intro x hx
    have hx_lt_one : x < 1 := lt_of_le_of_lt hx.2 hα_lt_one
    have hπ_raw : π x = x / α := by
      simpa [π, α] using example_6_23_pi2_eq_on_leftCell ht hft hf hx
    have hα_ne : α ≠ 0 := by
      linarith
    calc
      π x = x / α := hπ_raw
      _ = c₁ * x + d₁ := by
        rw [hc₁, hd₁_zero]
        field_simp [hα_ne]
        ring
      _ = π₁ x := by
        symm
        exact hd₁ hx
  · intro x hx
    have hx_lt_one : x < 1 := lt_of_le_of_lt hx.2 hα_lt_one
    have hπ_raw : π x = x / α := by
      simpa [π, α] using example_6_23_pi2_eq_on_leftCell ht hft hf hx
    have hα_ne : α ≠ 0 := by
      linarith
    calc
      π x = x / α := hπ_raw
      _ = c₂ * x + d₂ := by
        rw [hc₂, hd₂_zero]
        field_simp [hα_ne]
        ring
      _ = π₂ x := by
        symm
        exact hd₂ hx

/-- The midpoint components already take the four-piece values at the three canonical central
anchors `x`, `2 * x`, and `m`. -/
private theorem unshifted_midpointComponents_centralValues
    {t f : ℝ} (ht : 0 < t) (hft : 1 / 2 + t ≤ f) (hf : f < 1)
    {π₁ π₂ : ℝ → ℝ}
    (hπ₁ : pure_integer_valid_function_on_R f π₁)
    (hπ₂ : pure_integer_valid_function_on_R f π₂)
    (hmid : example_6_23_pi2 t f = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂) :
    let x : ℝ := (pi2MiddleLeftBreakpoint t f + pi2MiddleRightBreakpoint t f) / 3
    let y : ℝ := 2 * x
    let m : ℝ := (pi2MiddleLeftBreakpoint t f + pi2MiddleRightBreakpoint t f) / 2
    π₁ x = example_6_23_pi2 t f x ∧
      π₂ x = example_6_23_pi2 t f x ∧
        π₁ y = example_6_23_pi2 t f y ∧
          π₂ y = example_6_23_pi2 t f y ∧
            π₁ m = example_6_23_pi2 t f m ∧
              π₂ m = example_6_23_pi2 t f m := by
  dsimp only
  let β : ℝ := pi2MiddleLeftBreakpoint t f
  let γ : ℝ := pi2MiddleRightBreakpoint t f
  let x : ℝ := (β + γ) / 3
  let m : ℝ := (β + γ) / 2
  have hπ : pure_integer_minimal_valid_function_on_R f (example_6_23_pi2 t f) :=
    unshifted_isMinimal ht hft hf
  rcases midpointComponentsAreMinimalValidFunctionOnR hπ hπ₁ hπ₂ hmid with
    ⟨hπ₁_min, hπ₂_min⟩
  rcases pureIntegerMinimalValidFunctionOnR_periodicEndpoints hπ₁_min with
    ⟨hπ₁_periodic, _, _, _, _⟩
  rcases pureIntegerMinimalValidFunctionOnR_periodicEndpoints hπ₂_min with
    ⟨hπ₂_periodic, _, _, _, _⟩
  let hadd_transfer := scalarMidpointAdditivityTransfer hπ hπ₁ hπ₂ hmid
  have hsum : β + γ = 2 - f := by
    simpa [β, γ] using unshifted_middleBreakpoints_sum ht hft hf
  have hden : β + γ ≠ 0 := by
    have h2f : 0 < 2 - f := by linarith
    linarith
  have hβγ : β < γ := by
    simpa [β, γ] using (unshifted_breakpointOrder ht hft hf).2.2.1
  have hdouble : 2 * β ≤ γ := by
    simpa [β, γ] using unshifted_two_mul_middleLeft_le_middleRight ht hft hf
  have hx_mem : x ∈ Set.Icc β γ := by
    dsimp [x]
    constructor <;> linarith
  have h2x_mem : 2 * x ∈ Set.Icc β γ := by
    dsimp [x]
    constructor <;> linarith
  have hm_mem : m ∈ Set.Icc β γ := by
    dsimp [m]
    constructor <;> linarith
  have hπx_raw : example_6_23_pi2 t f x = x / (β + γ) := by
    have hx_mem' :
        x ∈ Set.Icc (pi2MiddleLeftBreakpoint t f) (pi2MiddleRightBreakpoint t f) := by
      simpa [β, γ] using hx_mem
    calc
      example_6_23_pi2 t f x = x / (2 - f) := by
        exact example_6_23_pi2_eq_on_closedCentralCell ht hft hf hx_mem'
      _ = x / (β + γ) := by rw [hsum]
  have hπ2x_raw : example_6_23_pi2 t f (2 * x) = (2 * x) / (β + γ) := by
    have h2x_mem' :
        2 * x ∈ Set.Icc (pi2MiddleLeftBreakpoint t f)
          (pi2MiddleRightBreakpoint t f) := by
      simpa [β, γ] using h2x_mem
    calc
      example_6_23_pi2 t f (2 * x) = (2 * x) / (2 - f) := by
        exact example_6_23_pi2_eq_on_closedCentralCell ht hft hf h2x_mem'
      _ = (2 * x) / (β + γ) := by rw [hsum]
  have hπm_raw : example_6_23_pi2 t f m = m / (β + γ) := by
    have hm_mem' :
        m ∈ Set.Icc (pi2MiddleLeftBreakpoint t f) (pi2MiddleRightBreakpoint t f) := by
      simpa [β, γ] using hm_mem
    calc
      example_6_23_pi2 t f m = m / (2 - f) := by
        exact example_6_23_pi2_eq_on_closedCentralCell ht hft hf hm_mem'
      _ = m / (β + γ) := by rw [hsum]
  have hπx : example_6_23_pi2 t f x = 1 / 3 := by
    calc
      example_6_23_pi2 t f x = x / (β + γ) := hπx_raw
      _ = 1 / 3 := by
        dsimp [x]
        field_simp [hden]
  have hπ2x : example_6_23_pi2 t f (2 * x) = 2 / 3 := by
    calc
      example_6_23_pi2 t f (2 * x) = (2 * x) / (β + γ) := hπ2x_raw
      _ = 2 / 3 := by
        dsimp [x]
        field_simp [hden]
  have hπm : example_6_23_pi2 t f m = 1 / 2 := by
    calc
      example_6_23_pi2 t f m = m / (β + γ) := hπm_raw
      _ = 1 / 2 := by
        dsimp [m]
        field_simp [hden]
  have hπ_add_xx :
      example_6_23_pi2 t f x + example_6_23_pi2 t f x =
        example_6_23_pi2 t f (x + x) := by
    calc
      example_6_23_pi2 t f x + example_6_23_pi2 t f x =
          x / (β + γ) + x / (β + γ) := by rw [hπx_raw]
      _ = (2 * x) / (β + γ) := by
        field_simp [hden]
        ring
      _ = example_6_23_pi2 t f (2 * x) := hπ2x_raw.symm
      _ = example_6_23_pi2 t f (x + x) := by
        congr 1
        ring
  have hπ₁_add : π₁ x + π₁ x = π₁ (2 * x) := by
    -- Genuine source additivity at `x+x` transfers to each midpoint component.
    simpa [two_mul] using (hadd_transfer hπ_add_xx).1
  have hπ₂_add : π₂ x + π₂ x = π₂ (2 * x) := by
    simpa [two_mul] using (hadd_transfer hπ_add_xx).2
  have hπ₁_shift_x : π₁ (-f - x) = π₁ (2 * x) := by
    calc
      π₁ (-f - x) = π₁ (((2 : ℤ) : ℝ) * 1 + (-f - x)) := by
        simpa [one_mul, add_assoc, add_left_comm, add_comm] using
          (hπ₁_periodic.int_mul (2 : ℤ) (-f - x)).symm
      _ = π₁ (2 - f - x) := by ring_nf
      _ = π₁ (2 * x) := by
        congr 1
        dsimp [x]
        linarith
  have hπ₂_shift_x : π₂ (-f - x) = π₂ (2 * x) := by
    calc
      π₂ (-f - x) = π₂ (((2 : ℤ) : ℝ) * 1 + (-f - x)) := by
        simpa [one_mul, add_assoc, add_left_comm, add_comm] using
          (hπ₂_periodic.int_mul (2 : ℤ) (-f - x)).symm
      _ = π₂ (2 - f - x) := by ring_nf
      _ = π₂ (2 * x) := by
        congr 1
        dsimp [x]
        linarith
  have hπ₁_sym_x : π₁ x + π₁ (2 * x) = 1 := by
    calc
      π₁ x + π₁ (2 * x) = π₁ x + π₁ (-f - x) := by rw [hπ₁_shift_x]
      _ = 1 := by
        simpa using pure_integer_minimal_valid_function_symmetry hπ₁_min (fun _ : Fin 1 ↦ x)
  have hπ₂_sym_x : π₂ x + π₂ (2 * x) = 1 := by
    calc
      π₂ x + π₂ (2 * x) = π₂ x + π₂ (-f - x) := by rw [hπ₂_shift_x]
      _ = 1 := by
        simpa using pure_integer_minimal_valid_function_symmetry hπ₂_min (fun _ : Fin 1 ↦ x)
  have hπ₁_x : π₁ x = 1 / 3 := by linarith
  have hπ₂_x : π₂ x = 1 / 3 := by linarith
  have hπ₁_2x : π₁ (2 * x) = 2 / 3 := by linarith
  have hπ₂_2x : π₂ (2 * x) = 2 / 3 := by linarith
  have hπ₁_shift_m : π₁ (-f - m) = π₁ m := by
    calc
      π₁ (-f - m) = π₁ (((2 : ℤ) : ℝ) * 1 + (-f - m)) := by
        simpa [one_mul, add_assoc, add_left_comm, add_comm] using
          (hπ₁_periodic.int_mul (2 : ℤ) (-f - m)).symm
      _ = π₁ (2 - f - m) := by ring_nf
      _ = π₁ m := by
        congr 1
        dsimp [m]
        linarith
  have hπ₂_shift_m : π₂ (-f - m) = π₂ m := by
    calc
      π₂ (-f - m) = π₂ (((2 : ℤ) : ℝ) * 1 + (-f - m)) := by
        simpa [one_mul, add_assoc, add_left_comm, add_comm] using
          (hπ₂_periodic.int_mul (2 : ℤ) (-f - m)).symm
      _ = π₂ (2 - f - m) := by ring_nf
      _ = π₂ m := by
        congr 1
        dsimp [m]
        linarith
  have hπ₁_m : π₁ m = 1 / 2 := by
    have hsym : π₁ m + π₁ m = 1 := by
      calc
        π₁ m + π₁ m = π₁ m + π₁ (-f - m) := by rw [hπ₁_shift_m]
        _ = 1 := by
          simpa using pure_integer_minimal_valid_function_symmetry hπ₁_min (fun _ : Fin 1 ↦ m)
    linarith
  have hπ₂_m : π₂ m = 1 / 2 := by
    have hsym : π₂ m + π₂ m = 1 := by
      calc
        π₂ m + π₂ m = π₂ m + π₂ (-f - m) := by rw [hπ₂_shift_m]
        _ = 1 := by
          simpa using pure_integer_minimal_valid_function_symmetry hπ₂_min (fun _ : Fin 1 ↦ m)
    linarith
  -- The solved normalized values coincide with the three source values computed above.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hπ₁_x.trans hπx.symm
  · exact hπ₂_x.trans hπx.symm
  · exact hπ₁_2x.trans hπ2x.symm
  · exact hπ₂_2x.trans hπ2x.symm
  · exact hπ₁_m.trans hπm.symm
  · exact hπ₂_m.trans hπm.symm

/-- Under the stronger parameter range, both midpoint components agree with `π₂` on the full
central cell. -/
private theorem unshifted_midpointComponents_eqOn_centralCell
    {t f : ℝ} (ht : 0 < t) (hstrong : 2 / 3 + t ≤ f) (hf : f < 1)
    {π₁ π₂ : ℝ → ℝ}
    (hπ₁ : pure_integer_valid_function_on_R f π₁)
    (hπ₂ : pure_integer_valid_function_on_R f π₂)
    (hmid : example_6_23_pi2 t f = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂) :
    Set.EqOn (example_6_23_pi2 t f) π₁
        (Set.Icc (pi2MiddleLeftBreakpoint t f) (pi2MiddleRightBreakpoint t f)) ∧
      Set.EqOn (example_6_23_pi2 t f) π₂
        (Set.Icc (pi2MiddleLeftBreakpoint t f) (pi2MiddleRightBreakpoint t f)) := by
  have hft : 1 / 2 + t ≤ f := by
    linarith
  let β : ℝ := pi2MiddleLeftBreakpoint t f
  let γ : ℝ := pi2MiddleRightBreakpoint t f
  let x : ℝ := (β + γ) / 3
  let y : ℝ := 2 * x
  let m : ℝ := (β + γ) / 2
  let π : ℝ → ℝ := example_6_23_pi2 t f
  have hπ : pure_integer_minimal_valid_function_on_R f π :=
    unshifted_isMinimal ht hft hf
  rcases midpointComponentsAreMinimalValidFunctionOnR hπ hπ₁ hπ₂ hmid with
    ⟨hπ₁_min, hπ₂_min⟩
  rcases pureIntegerMinimalValidFunctionOnR_periodicEndpoints hπ₁_min with
    ⟨hπ₁_periodic, _, _, _, hπ₁_bdd⟩
  rcases pureIntegerMinimalValidFunctionOnR_periodicEndpoints hπ₂_min with
    ⟨hπ₂_periodic, _, _, _, hπ₂_bdd⟩
  rcases unshifted_midpointComponents_centralValues ht hft hf hπ₁ hπ₂ hmid with
    ⟨hx₁, hx₂, hy₁, hy₂, hm₁, hm₂⟩
  let hadd_transfer := scalarMidpointAdditivityTransfer hπ hπ₁ hπ₂ hmid
  have hβγ : β < γ := by
    simpa [β, γ] using (unshifted_breakpointOrder ht hft hf).2.2.1
  have hcoverage : β ≤ (β + γ) / 4 := by
    exact (unshifted_centralCoverage_iff ht hft hf).2 hstrong
  have hsum : β + γ = 2 - f := by
    simpa [β, γ] using unshifted_middleBreakpoints_sum ht hft hf
  have h2f_pos : 0 < 2 - f := by linarith
  have h2f_ne : 2 - f ≠ 0 := ne_of_gt h2f_pos
  have hβ_lt_x : β < x := by
    dsimp [x]
    linarith [hcoverage, hβγ]
  have hβ_nonneg : 0 ≤ β := by
    exact ((unshifted_breakpointOrder ht hft hf).1.trans
      (unshifted_breakpointOrder ht hft hf).2.1).le
  have hx_le_γ : x ≤ γ := by
    dsimp [x]
    linarith
  have hy_le_γ : y ≤ γ := by
    dsimp [y, x]
    linarith
  have hm_lt_y : m < y := by
    dsimp [m, y, x]
    linarith [hβγ]
  have hm_mem_AB : m ∈ Set.Icc (2 * β) y := by
    constructor
    · dsimp [m]
      linarith [hcoverage]
    · exact hm_lt_y.le
  have hy_mem_AB : y ∈ Set.Icc (2 * β) y := by
    constructor
    · dsimp [y, x]
      linarith [hcoverage]
    · exact le_rfl
  have hx_mem_A : x ∈ Set.Icc β x := by
    exact ⟨hβ_lt_x.le, le_rfl⟩
  have hπ_add :
      ∀ ⦃u v : ℝ⦄, u ∈ Set.Icc β x → v ∈ Set.Icc β x →
        π u + π v = π (u + v) := by
    intro u v hu hv
    have hu_central : u ∈ Set.Icc β γ := by
      constructor
      · exact hu.1
      · exact hu.2.trans hx_le_γ
    have hv_central : v ∈ Set.Icc β γ := by
      constructor
      · exact hv.1
      · exact hv.2.trans hx_le_γ
    have huv_central : u + v ∈ Set.Icc β γ := by
      constructor
      · linarith [hu.1, hv.1, hβ_nonneg]
      · have huv_le_y : u + v ≤ y := by
          dsimp [y]
          linarith [hu.2, hv.2]
        exact huv_le_y.trans hy_le_γ
    -- On this lower central rectangle, all three source points stay on the same central branch.
    change example_6_23_pi2 t f u + example_6_23_pi2 t f v = example_6_23_pi2 t f (u + v)
    rw [example_6_23_pi2_eq_on_closedCentralCell ht hft hf (by simpa [β, γ] using hu_central),
      example_6_23_pi2_eq_on_closedCentralCell ht hft hf (by simpa [β, γ] using hv_central),
      example_6_23_pi2_eq_on_closedCentralCell ht hft hf (by simpa [β, γ] using huv_central)]
    field_simp [h2f_ne]
  have hπ₁_add :
      ∀ ⦃u v : ℝ⦄, u ∈ Set.Icc β x → v ∈ Set.Icc β x →
        π₁ u + π₁ v = π₁ (u + v) := by
    intro u v hu hv
    exact (hadd_transfer (hπ_add hu hv)).1
  have hπ₂_add :
      ∀ ⦃u v : ℝ⦄, u ∈ Set.Icc β x → v ∈ Set.Icc β x →
        π₂ u + π₂ v = π₂ (u + v) := by
    intro u v hu hv
    exact (hadd_transfer (hπ_add hu hv)).2
  rcases interval_lemma_affine_with_common_slope
      (f := π₁) (a₁ := β) (a₂ := x) (b₁ := β) (b₂ := x)
      hπ₁_bdd hβ_lt_x hβ_lt_x
      (by
        intro u v hu hv
        exact hπ₁_add hu hv) with
    ⟨c₁, gA₁, _gB₁, gAB₁, hgA₁, hgAeq₁, _hgB₁, _hgBeq₁, hgAB₁, hgABeq₁⟩
  rcases interval_lemma_affine_with_common_slope
      (f := π₂) (a₁ := β) (a₂ := x) (b₁ := β) (b₂ := x)
      hπ₂_bdd hβ_lt_x hβ_lt_x
      (by
        intro u v hu hv
        exact hπ₂_add hu hv) with
    ⟨c₂, gA₂, _gB₂, gAB₂, hgA₂, hgAeq₂, _hgB₂, _hgBeq₂, hgAB₂, hgABeq₂⟩
  have hπ₁_affine_A :
      ∃ g : ℝ →ᵃ[ℝ] ℝ,
        g.linear = (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight c₁ ∧
          Set.EqOn π₁ g (Set.Icc β x) := by
    exact ⟨gA₁, hgA₁, hgAeq₁⟩
  have hπ₂_affine_A :
      ∃ g : ℝ →ᵃ[ℝ] ℝ,
        g.linear = (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight c₂ ∧
          Set.EqOn π₂ g (Set.Icc β x) := by
    exact ⟨gA₂, hgA₂, hgAeq₂⟩
  have hπ₁_affine_AB :
      ∃ g : ℝ →ᵃ[ℝ] ℝ,
        g.linear = (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight c₁ ∧
          Set.EqOn π₁ g (Set.Icc (2 * β) y) := by
    refine ⟨gAB₁, hgAB₁, ?_⟩
    simpa [y, x, two_mul, add_assoc, add_left_comm, add_comm] using hgABeq₁
  have hπ₂_affine_AB :
      ∃ g : ℝ →ᵃ[ℝ] ℝ,
        g.linear = (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight c₂ ∧
          Set.EqOn π₂ g (Set.Icc (2 * β) y) := by
    refine ⟨gAB₂, hgAB₂, ?_⟩
    simpa [y, x, two_mul, add_assoc, add_left_comm, add_comm] using hgABeq₂
  rcases (exists_affineMap_eqOn_iff (f := π₁) (s := Set.Icc β x) (c := c₁)).1
      hπ₁_affine_A with ⟨d₁A, hd₁A⟩
  rcases (exists_affineMap_eqOn_iff (f := π₂) (s := Set.Icc β x) (c := c₂)).1
      hπ₂_affine_A with ⟨d₂A, hd₂A⟩
  rcases (exists_affineMap_eqOn_iff (f := π₁) (s := Set.Icc (2 * β) y) (c := c₁)).1
      hπ₁_affine_AB with ⟨d₁AB, hd₁AB⟩
  rcases (exists_affineMap_eqOn_iff (f := π₂) (s := Set.Icc (2 * β) y) (c := c₂)).1
      hπ₂_affine_AB with ⟨d₂AB, hd₂AB⟩
  have hπ_source_A :
      Set.EqOn π (fun u ↦ (1 / (2 - f)) * u + 0) (Set.Icc β x) := by
    intro u hu
    have hu_central : u ∈ Set.Icc β γ := by
      constructor
      · exact hu.1
      · exact hu.2.trans hx_le_γ
    calc
      π u = u / (2 - f) := by
        simpa [π, β, γ] using example_6_23_pi2_eq_on_closedCentralCell ht hft hf hu_central
      _ = (1 / (2 - f)) * u + 0 := by
        field_simp [h2f_ne]
        ring
  have hπ_source_AB :
      Set.EqOn π (fun u ↦ (1 / (2 - f)) * u + 0) (Set.Icc (2 * β) y) := by
    intro u hu
    have hu_central : u ∈ Set.Icc β γ := by
      constructor
      · linarith [hu.1, hβ_nonneg]
      · exact hu.2.trans hy_le_γ
    calc
      π u = u / (2 - f) := by
        simpa [π, β, γ] using example_6_23_pi2_eq_on_closedCentralCell ht hft hf hu_central
      _ = (1 / (2 - f)) * u + 0 := by
        field_simp [h2f_ne]
        ring
  have hc₁ : c₁ = 1 / (2 - f) := by
    have hm_compare : c₁ * m + d₁AB = (1 / (2 - f)) * m + 0 := by
      calc
        c₁ * m + d₁AB = π₁ m := (hd₁AB hm_mem_AB).symm
        _ = π m := hm₁
        _ = (1 / (2 - f)) * m + 0 := by
          simpa using hπ_source_AB hm_mem_AB
    have hy_compare : c₁ * y + d₁AB = (1 / (2 - f)) * y + 0 := by
      calc
        c₁ * y + d₁AB = π₁ y := (hd₁AB hy_mem_AB).symm
        _ = π y := hy₁
        _ = (1 / (2 - f)) * y + 0 := by
          simpa using hπ_source_AB hy_mem_AB
    exact Real.affine_slope_eq_of_eq_at_two_points hm_lt_y hm_compare hy_compare
  have hc₂ : c₂ = 1 / (2 - f) := by
    have hm_compare : c₂ * m + d₂AB = (1 / (2 - f)) * m + 0 := by
      calc
        c₂ * m + d₂AB = π₂ m := (hd₂AB hm_mem_AB).symm
        _ = π m := hm₂
        _ = (1 / (2 - f)) * m + 0 := by
          simpa using hπ_source_AB hm_mem_AB
    have hy_compare : c₂ * y + d₂AB = (1 / (2 - f)) * y + 0 := by
      calc
        c₂ * y + d₂AB = π₂ y := (hd₂AB hy_mem_AB).symm
        _ = π y := hy₂
        _ = (1 / (2 - f)) * y + 0 := by
          simpa using hπ_source_AB hy_mem_AB
    exact Real.affine_slope_eq_of_eq_at_two_points hm_lt_y hm_compare hy_compare
  have hπ₁_affine_A_fixed :
      Set.EqOn π₁ (fun u ↦ (1 / (2 - f)) * u + d₁A) (Set.Icc β x) := by
    intro u hu
    simpa [hc₁, add_assoc, add_left_comm, add_comm, mul_assoc, mul_comm, mul_left_comm] using
      hd₁A hu
  have hπ₂_affine_A_fixed :
      Set.EqOn π₂ (fun u ↦ (1 / (2 - f)) * u + d₂A) (Set.Icc β x) := by
    intro u hu
    simpa [hc₂, add_assoc, add_left_comm, add_comm, mul_assoc, mul_comm, mul_left_comm] using
      hd₂A hu
  have hπ₁_affine_AB_fixed :
      Set.EqOn π₁ (fun u ↦ (1 / (2 - f)) * u + d₁AB) (Set.Icc (2 * β) y) := by
    intro u hu
    simpa [hc₁, add_assoc, add_left_comm, add_comm, mul_assoc, mul_comm, mul_left_comm] using
      hd₁AB hu
  have hπ₂_affine_AB_fixed :
      Set.EqOn π₂ (fun u ↦ (1 / (2 - f)) * u + d₂AB) (Set.Icc (2 * β) y) := by
    intro u hu
    simpa [hc₂, add_assoc, add_left_comm, add_comm, mul_assoc, mul_comm, mul_left_comm] using
      hd₂AB hu
  have hA₁ : Set.EqOn π π₁ (Set.Icc β x) := by
    exact Real.eqOn_Icc_of_same_affine_slope hx_mem_A hπ_source_A hπ₁_affine_A_fixed hx₁.symm
  have hA₂ : Set.EqOn π π₂ (Set.Icc β x) := by
    exact Real.eqOn_Icc_of_same_affine_slope hx_mem_A hπ_source_A hπ₂_affine_A_fixed hx₂.symm
  have hAB₁ : Set.EqOn π π₁ (Set.Icc (2 * β) y) := by
    exact
      Real.eqOn_Icc_of_same_affine_slope hm_mem_AB hπ_source_AB hπ₁_affine_AB_fixed hm₁.symm
  have hAB₂ : Set.EqOn π π₂ (Set.Icc (2 * β) y) := by
    exact
      Real.eqOn_Icc_of_same_affine_slope hm_mem_AB hπ_source_AB hπ₂_affine_AB_fixed hm₂.symm
  have hπ_reflect (u : ℝ) : π u + π (β + γ - u) = 1 := by
    have hbase : π u + π (-f - u) = 1 := unshifted_symmetry ht hft hf u
    have hshift :
        π (-f - u) = π (β + γ - u) := by
      calc
        π (-f - u) = π ((((2 : ℤ) : ℝ) * 1) + (-f - u)) := by
          simpa [π, one_mul, add_assoc, add_left_comm, add_comm] using
            ((example_6_23_pi2_periodic t f).int_mul (2 : ℤ) (-f - u)).symm
        _ = π (2 - f - u) := by
          congr 1
          ring
        _ = π (β + γ - u) := by
          rw [hsum]
    rw [hshift] at hbase
    exact hbase
  have hπ₁_reflect (u : ℝ) : π₁ u + π₁ (β + γ - u) = 1 := by
    have hbase :
        π₁ u + π₁ (-f - u) = 1 := by
      simpa using pure_integer_minimal_valid_function_symmetry hπ₁_min (fun _ : Fin 1 ↦ u)
    have hshift :
        π₁ (-f - u) = π₁ (β + γ - u) := by
      calc
        π₁ (-f - u) = π₁ ((((2 : ℤ) : ℝ) * 1) + (-f - u)) := by
          simpa [one_mul, add_assoc, add_left_comm, add_comm] using
            (hπ₁_periodic.int_mul (2 : ℤ) (-f - u)).symm
        _ = π₁ (2 - f - u) := by
          congr 1
          ring
        _ = π₁ (β + γ - u) := by
          rw [hsum]
    rw [hshift] at hbase
    exact hbase
  have hπ₂_reflect (u : ℝ) : π₂ u + π₂ (β + γ - u) = 1 := by
    have hbase :
        π₂ u + π₂ (-f - u) = 1 := by
      simpa using pure_integer_minimal_valid_function_symmetry hπ₂_min (fun _ : Fin 1 ↦ u)
    have hshift :
        π₂ (-f - u) = π₂ (β + γ - u) := by
      calc
        π₂ (-f - u) = π₂ ((((2 : ℤ) : ℝ) * 1) + (-f - u)) := by
          simpa [one_mul, add_assoc, add_left_comm, add_comm] using
            (hπ₂_periodic.int_mul (2 : ℤ) (-f - u)).symm
        _ = π₂ (2 - f - u) := by
          congr 1
          ring
        _ = π₂ (β + γ - u) := by
          rw [hsum]
    rw [hshift] at hbase
    exact hbase
  constructor
  · intro u hu
    by_cases hu_lower : u ≤ x
    · exact hA₁ ⟨hu.1, hu_lower⟩
    · by_cases hu_upper : u ≤ y
      · by_cases hu_ab : 2 * β ≤ u
        · exact hAB₁ ⟨hu_ab, hu_upper⟩
        · let v : ℝ := β + γ - u
          have hv_mem : v ∈ Set.Icc (2 * β) y := by
            constructor
            · dsimp [v]
              have hu_lt : u < 2 * β := lt_of_not_ge hu_ab
              linarith [hcoverage, hu_lt]
            · have hu_gt : x < u := lt_of_not_ge hu_lower
              dsimp [v, y, x] at hu_gt ⊢
              linarith
          have hv_eq : π v = π₁ v := by
            exact hAB₁ hv_mem
          have hsource := hπ_reflect u
          have hcomponent := hπ₁_reflect u
          dsimp [v] at hv_eq
          linarith
      · let v : ℝ := β + γ - u
        have hv_mem : v ∈ Set.Icc β x := by
          constructor
          · dsimp [v]
            linarith [hu.2]
          · have hu_gt : y < u := lt_of_not_ge hu_upper
            dsimp [v, y, x] at hu_gt ⊢
            linarith
        have hv_eq : π v = π₁ v := by
          exact hA₁ hv_mem
        have hsource := hπ_reflect u
        have hcomponent := hπ₁_reflect u
        dsimp [v] at hv_eq
        linarith
  · intro u hu
    by_cases hu_lower : u ≤ x
    · exact hA₂ ⟨hu.1, hu_lower⟩
    · by_cases hu_upper : u ≤ y
      · by_cases hu_ab : 2 * β ≤ u
        · exact hAB₂ ⟨hu_ab, hu_upper⟩
        · let v : ℝ := β + γ - u
          have hv_mem : v ∈ Set.Icc (2 * β) y := by
            constructor
            · dsimp [v]
              have hu_lt : u < 2 * β := lt_of_not_ge hu_ab
              linarith [hcoverage, hu_lt]
            · have hu_gt : x < u := lt_of_not_ge hu_lower
              dsimp [v, y, x] at hu_gt ⊢
              linarith
          have hv_eq : π v = π₂ v := by
            exact hAB₂ hv_mem
          have hsource := hπ_reflect u
          have hcomponent := hπ₂_reflect u
          dsimp [v] at hv_eq
          linarith
      · let v : ℝ := β + γ - u
        have hv_mem : v ∈ Set.Icc β x := by
          constructor
          · dsimp [v]
            linarith [hu.2]
          · have hu_gt : y < u := lt_of_not_ge hu_upper
            dsimp [v, y, x] at hu_gt ⊢
            linarith
        have hv_eq : π v = π₂ v := by
          exact hA₂ hv_mem
        have hsource := hπ_reflect u
        have hcomponent := hπ₂_reflect u
        dsimp [v] at hv_eq
        linarith

/-- Once the central cell is fixed, the common negative-slope branch forces both midpoint
components to agree with `π₂` on the closed right cell. -/
private theorem unshifted_midpointComponents_eqOn_rightCell
    {t f : ℝ} (ht : 0 < t) (hstrong : 2 / 3 + t ≤ f) (hf : f < 1)
    {π₁ π₂ : ℝ → ℝ}
    (hπ₁ : pure_integer_valid_function_on_R f π₁)
    (hπ₂ : pure_integer_valid_function_on_R f π₂)
    (hmid : example_6_23_pi2 t f = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂) :
    Set.EqOn (example_6_23_pi2 t f) π₁ (Set.Icc (pi2MiddleRightBreakpoint t f) 1) ∧
      Set.EqOn (example_6_23_pi2 t f) π₂ (Set.Icc (pi2MiddleRightBreakpoint t f) 1) := by
  have hft : 1 / 2 + t ≤ f := by
    linarith
  let γ : ℝ := pi2MiddleRightBreakpoint t f
  let q : ℝ := (γ + 1) / 2
  let π : ℝ → ℝ := example_6_23_pi2 t f
  have hπ : pure_integer_minimal_valid_function_on_R f π :=
    unshifted_isMinimal ht hft hf
  rcases midpointComponentsAreMinimalValidFunctionOnR hπ hπ₁ hπ₂ hmid with
    ⟨hπ₁_min, hπ₂_min⟩
  rcases pureIntegerMinimalValidFunctionOnR_periodicEndpoints hπ₁_min with
    ⟨hπ₁_periodic, _, hπ₁_one, _, hπ₁_bdd⟩
  rcases pureIntegerMinimalValidFunctionOnR_periodicEndpoints hπ₂_min with
    ⟨hπ₂_periodic, _, hπ₂_one, _, hπ₂_bdd⟩
  let hadd_transfer := scalarMidpointAdditivityTransfer hπ hπ₁ hπ₂ hmid
  have hγ_lt_one : γ < 1 := by
    simpa [γ] using (unshifted_breakpointOrder ht hft hf).2.2.2
  have hq_lt_one : q < 1 := by
    dsimp [q]
    linarith
  have hγ_mem : γ ∈ Set.Icc γ 1 := ⟨le_rfl, hγ_lt_one.le⟩
  have hγ_central :
      γ ∈ Set.Icc (pi2MiddleLeftBreakpoint t f) (pi2MiddleRightBreakpoint t f) :=
    ⟨(unshifted_breakpointOrder ht hft hf).2.2.1.le, le_rfl⟩
  have hright := unshifted_midpointComponents_eqOn_centralCell ht hstrong hf hπ₁ hπ₂ hmid
  have hγ_eq₁ : π γ = π₁ γ := hright.1 hγ_central
  have hγ_eq₂ : π γ = π₂ γ := hright.2 hγ_central
  have hγ_le_q : γ ≤ q := by
    dsimp [q]
    linarith
  have hone_source : π 1 = 0 := by
    simpa [π] using (unshifted_keyValues ht hft hf).2.2
  have hπ_add :
      ∀ ⦃u v : ℝ⦄, u ∈ Set.Icc q 1 → v ∈ Set.Icc q 1 →
        π u + π v = π (u + v) := by
    intro u v hu hv
    have hu_right : u ∈ Set.Icc γ 1 := by
      constructor
      · exact hγ_le_q.trans hu.1
      · exact hu.2
    have hv_right : v ∈ Set.Icc γ 1 := by
      constructor
      · exact hγ_le_q.trans hv.1
      · exact hv.2
    have huv_right : u + v - 1 ∈ Set.Icc γ 1 := by
      constructor
      · have hu_lower := hu.1
        have hv_lower := hv.1
        dsimp [q] at hu_lower hv_lower
        linarith
      · linarith [hu.2, hv.2]
    -- High enough in the right cell, periodicity converts the sum back to the same negative slope.
    calc
      π u + π v = (1 - u) / t + (1 - v) / t := by
        change example_6_23_pi2 t f u + example_6_23_pi2 t f v = _
        rw [example_6_23_pi2_eq_on_closedRightCell ht hft hf (by simpa [γ] using hu_right),
          example_6_23_pi2_eq_on_closedRightCell ht hft hf (by simpa [γ] using hv_right)]
      _ = (1 - (u + v - 1)) / t := by ring
      _ = π (u + v - 1) := by
        symm
        simpa [γ] using example_6_23_pi2_eq_on_closedRightCell ht hft hf huv_right
      _ = π (u + v) := by
        simpa [π, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
          (example_6_23_pi2_periodic t f (u + v - 1)).symm
  have hπ₁_add :
      ∀ ⦃u v : ℝ⦄, u ∈ Set.Icc q 1 → v ∈ Set.Icc q 1 →
        π₁ u + π₁ v = π₁ (u + v) := by
    intro u v hu hv
    exact (hadd_transfer (hπ_add hu hv)).1
  have hπ₂_add :
      ∀ ⦃u v : ℝ⦄, u ∈ Set.Icc q 1 → v ∈ Set.Icc q 1 →
        π₂ u + π₂ v = π₂ (u + v) := by
    intro u v hu hv
    exact (hadd_transfer (hπ_add hu hv)).2
  rcases interval_lemma_affine_with_common_slope
      (f := π₁) (a₁ := q) (a₂ := 1) (b₁ := q) (b₂ := 1)
      hπ₁_bdd hq_lt_one hq_lt_one
      (by
        intro u v hu hv
        exact hπ₁_add hu hv) with
    ⟨c₁, _gA₁, _gB₁, gAB₁, _hgA₁, _hgAeq₁, _hgB₁, _hgBeq₁, hgAB₁, hgABeq₁⟩
  rcases interval_lemma_affine_with_common_slope
      (f := π₂) (a₁ := q) (a₂ := 1) (b₁ := q) (b₂ := 1)
      hπ₂_bdd hq_lt_one hq_lt_one
      (by
        intro u v hu hv
        exact hπ₂_add hu hv) with
    ⟨c₂, _gA₂, _gB₂, gAB₂, _hgA₂, _hgAeq₂, _hgB₂, _hgBeq₂, hgAB₂, hgABeq₂⟩
  have hπ₁_affine_shift :
      ∃ g : ℝ →ᵃ[ℝ] ℝ,
        g.linear = (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight c₁ ∧
          Set.EqOn π₁ g (Set.Icc (γ + 1) (1 + 1)) := by
    refine ⟨gAB₁, hgAB₁, ?_⟩
    simpa [γ, q, add_assoc, add_left_comm, add_comm] using hgABeq₁
  have hπ₂_affine_shift :
      ∃ g : ℝ →ᵃ[ℝ] ℝ,
        g.linear = (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight c₂ ∧
          Set.EqOn π₂ g (Set.Icc (γ + 1) (1 + 1)) := by
    refine ⟨gAB₂, hgAB₂, ?_⟩
    simpa [γ, q, add_assoc, add_left_comm, add_comm] using hgABeq₂
  rcases (exists_affineMap_eqOn_iff (f := π₁) (s := Set.Icc (γ + 1) (1 + 1)) (c := c₁)).1
      hπ₁_affine_shift with ⟨d₁', hd₁'⟩
  rcases (exists_affineMap_eqOn_iff (f := π₂) (s := Set.Icc (γ + 1) (1 + 1)) (c := c₂)).1
      hπ₂_affine_shift with ⟨d₂', hd₂'⟩
  have hπ₁_affine_right :
      Set.EqOn π₁ (fun u ↦ c₁ * u + (c₁ + d₁')) (Set.Icc γ 1) :=
    Function.Periodic.eqOn_affine_of_unitTranslate hπ₁_periodic hd₁'
  have hπ₂_affine_right :
      Set.EqOn π₂ (fun u ↦ c₂ * u + (c₂ + d₂')) (Set.Icc γ 1) :=
    Function.Periodic.eqOn_affine_of_unitTranslate hπ₂_periodic hd₂'
  let sigma : ℝ := -1 / t
  have hπ_source_right :
      Set.EqOn π (fun u ↦ sigma * u - sigma) (Set.Icc γ 1) := by
    intro u hu
    calc
      π u = (1 - u) / t := by
        simpa [π, γ] using example_6_23_pi2_eq_on_closedRightCell ht hft hf hu
      _ = sigma * u - sigma := by
        dsimp [sigma]
        ring
  have hone_mem : (1 : ℝ) ∈ Set.Icc γ 1 := by
    exact ⟨hγ_lt_one.le, le_rfl⟩
  have hc₁ : c₁ = sigma := by
    have hγ_compare : c₁ * γ + (c₁ + d₁') = sigma * γ - sigma := by
      calc
        c₁ * γ + (c₁ + d₁') = π₁ γ := (hπ₁_affine_right hγ_mem).symm
        _ = π γ := hγ_eq₁.symm
        _ = sigma * γ - sigma := hπ_source_right hγ_mem
    have h1_compare : c₁ * 1 + (c₁ + d₁') = sigma * 1 - sigma := by
      calc
        c₁ * 1 + (c₁ + d₁') = π₁ 1 := (hπ₁_affine_right hone_mem).symm
        _ = 0 := hπ₁_one
        _ = π 1 := hone_source.symm
        _ = sigma * 1 - sigma := by
          rw [hone_source]
          ring
    exact Real.affine_slope_eq_of_eq_at_two_points hγ_lt_one hγ_compare h1_compare
  have hc₂ : c₂ = sigma := by
    have hγ_compare : c₂ * γ + (c₂ + d₂') = sigma * γ - sigma := by
      calc
        c₂ * γ + (c₂ + d₂') = π₂ γ := (hπ₂_affine_right hγ_mem).symm
        _ = π γ := hγ_eq₂.symm
        _ = sigma * γ - sigma := hπ_source_right hγ_mem
    have h1_compare : c₂ * 1 + (c₂ + d₂') = sigma * 1 - sigma := by
      calc
        c₂ * 1 + (c₂ + d₂') = π₂ 1 := (hπ₂_affine_right hone_mem).symm
        _ = 0 := hπ₂_one
        _ = π 1 := hone_source.symm
        _ = sigma * 1 - sigma := by
          rw [hone_source]
          ring
    exact Real.affine_slope_eq_of_eq_at_two_points hγ_lt_one hγ_compare h1_compare
  have hπ₁_right_fixed :
      Set.EqOn π₁ (fun u ↦ sigma * u + (c₁ + d₁')) (Set.Icc γ 1) := by
    intro u hu
    simpa [hc₁] using hπ₁_affine_right hu
  have hπ₂_right_fixed :
      Set.EqOn π₂ (fun u ↦ sigma * u + (c₂ + d₂')) (Set.Icc γ 1) := by
    intro u hu
    simpa [hc₂] using hπ₂_affine_right hu
  constructor
  · exact Real.eqOn_Icc_of_same_affine_slope hγ_mem hπ_source_right hπ₁_right_fixed hγ_eq₁
  · exact Real.eqOn_Icc_of_same_affine_slope hγ_mem hπ_source_right hπ₂_right_fixed hγ_eq₂

/-- After the left and central cells are rigid, symmetry transports equality to the descending
cell and the right cell. -/
private theorem unshifted_midpointComponents_eqOn_remainingCells
    {t f : ℝ} (ht : 0 < t) (hstrong : 2 / 3 + t ≤ f) (hf : f < 1)
    {π₁ π₂ : ℝ → ℝ}
    (hπ₁ : pure_integer_valid_function_on_R f π₁)
    (hπ₂ : pure_integer_valid_function_on_R f π₂)
    (hmid : example_6_23_pi2 t f = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂) :
    Set.EqOn (example_6_23_pi2 t f) π₁
        (Set.Icc (pi2LeftBreakpoint t f) (pi2MiddleLeftBreakpoint t f)) ∧
      Set.EqOn (example_6_23_pi2 t f) π₂
        (Set.Icc (pi2LeftBreakpoint t f) (pi2MiddleLeftBreakpoint t f)) ∧
          Set.EqOn (example_6_23_pi2 t f) π₁
            (Set.Icc (pi2MiddleRightBreakpoint t f) 1) ∧
            Set.EqOn (example_6_23_pi2 t f) π₂
              (Set.Icc (pi2MiddleRightBreakpoint t f) 1) := by
  have hft : 1 / 2 + t ≤ f := by
    linarith
  let α : ℝ := pi2LeftBreakpoint t f
  let β : ℝ := pi2MiddleLeftBreakpoint t f
  let γ : ℝ := pi2MiddleRightBreakpoint t f
  let π : ℝ → ℝ := example_6_23_pi2 t f
  have hπ : pure_integer_minimal_valid_function_on_R f π :=
    unshifted_isMinimal ht hft hf
  rcases midpointComponentsAreMinimalValidFunctionOnR hπ hπ₁ hπ₂ hmid with
    ⟨hπ₁_min, hπ₂_min⟩
  rcases pureIntegerMinimalValidFunctionOnR_periodicEndpoints hπ₁_min with
    ⟨hπ₁_periodic, _, _, _, _⟩
  rcases pureIntegerMinimalValidFunctionOnR_periodicEndpoints hπ₂_min with
    ⟨hπ₂_periodic, _, _, _, _⟩
  have hright := unshifted_midpointComponents_eqOn_rightCell ht hstrong hf hπ₁ hπ₂ hmid
  have hsum : β + γ = 2 - f := by
    simpa [β, γ] using unshifted_middleBreakpoints_sum ht hft hf
  have hπ_reflect (u : ℝ) : π u + π (1 + α - u) = 1 := by
    have hbase : π u + π (-f - u) = 1 := unshifted_symmetry ht hft hf u
    have hshift :
        π (-f - u) = π (1 + α - u) := by
      calc
        π (-f - u) = π ((((2 : ℤ) : ℝ) * 1) + (-f - u)) := by
          simpa [π, one_mul, add_assoc, add_left_comm, add_comm] using
            ((example_6_23_pi2_periodic t f).int_mul (2 : ℤ) (-f - u)).symm
        _ = π (2 - f - u) := by
          congr 1
          ring
        _ = π (1 + α - u) := by
          dsimp [α, pi2LeftBreakpoint]
          ring
    rw [hshift] at hbase
    exact hbase
  have hπ₁_reflect (u : ℝ) : π₁ u + π₁ (1 + α - u) = 1 := by
    have hbase :
        π₁ u + π₁ (-f - u) = 1 := by
      simpa using pure_integer_minimal_valid_function_symmetry hπ₁_min (fun _ : Fin 1 ↦ u)
    have hshift :
        π₁ (-f - u) = π₁ (1 + α - u) := by
      calc
        π₁ (-f - u) = π₁ ((((2 : ℤ) : ℝ) * 1) + (-f - u)) := by
          simpa [one_mul, add_assoc, add_left_comm, add_comm] using
            (hπ₁_periodic.int_mul (2 : ℤ) (-f - u)).symm
        _ = π₁ (2 - f - u) := by
          congr 1
          ring
        _ = π₁ (1 + α - u) := by
          dsimp [α, pi2LeftBreakpoint]
          ring
    rw [hshift] at hbase
    exact hbase
  have hπ₂_reflect (u : ℝ) : π₂ u + π₂ (1 + α - u) = 1 := by
    have hbase :
        π₂ u + π₂ (-f - u) = 1 := by
      simpa using pure_integer_minimal_valid_function_symmetry hπ₂_min (fun _ : Fin 1 ↦ u)
    have hshift :
        π₂ (-f - u) = π₂ (1 + α - u) := by
      calc
        π₂ (-f - u) = π₂ ((((2 : ℤ) : ℝ) * 1) + (-f - u)) := by
          simpa [one_mul, add_assoc, add_left_comm, add_comm] using
            (hπ₂_periodic.int_mul (2 : ℤ) (-f - u)).symm
        _ = π₂ (2 - f - u) := by
          congr 1
          ring
        _ = π₂ (1 + α - u) := by
          dsimp [α, pi2LeftBreakpoint]
          ring
    rw [hshift] at hbase
    exact hbase
  have hdesc₁ :
      Set.EqOn π π₁ (Set.Icc α β) := by
    intro u hu
    let v : ℝ := 1 + α - u
    have hv_mem : v ∈ Set.Icc γ 1 := by
      constructor
      · dsimp [v]
        have hupper : u ≤ β := hu.2
        have hwidth : 1 + α = 2 - f := by
          dsimp [α, pi2LeftBreakpoint]
          ring
        linarith
      · dsimp [v]
        have hlower : α ≤ u := hu.1
        linarith
    have hv_eq : π v = π₁ v := by
      exact hright.1 hv_mem
    have hsource := hπ_reflect u
    have hcomponent := hπ₁_reflect u
    dsimp [v] at hv_eq
    linarith
  have hdesc₂ :
      Set.EqOn π π₂ (Set.Icc α β) := by
    intro u hu
    let v : ℝ := 1 + α - u
    have hv_mem : v ∈ Set.Icc γ 1 := by
      constructor
      · dsimp [v]
        have hupper : u ≤ β := hu.2
        have hwidth : 1 + α = 2 - f := by
          dsimp [α, pi2LeftBreakpoint]
          ring
        linarith
      · dsimp [v]
        have hlower : α ≤ u := hu.1
        linarith
    have hv_eq : π v = π₂ v := by
      exact hright.2 hv_mem
    have hsource := hπ_reflect u
    have hcomponent := hπ₂_reflect u
    dsimp [v] at hv_eq
    linarith
  exact ⟨hdesc₁, hdesc₂, hright.1, hright.2⟩

/-- If `0 < t`, `2 / 3 + t ≤ f`, and `f < 1`, two valid scalar functions whose midpoint is the
unshifted four-piece function agree with it throughout `[0, 1]`. -/
theorem unshifted_midpointComponents_eqOn_unitInterval
    {t f : ℝ} (ht : 0 < t) (hstrong : 2 / 3 + t ≤ f) (hf : f < 1)
    {π₁ π₂ : ℝ → ℝ}
    (hπ₁ : pure_integer_valid_function_on_R f π₁)
    (hπ₂ : pure_integer_valid_function_on_R f π₂)
    (hmid : example_6_23_pi2 t f = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂) :
    Set.EqOn (example_6_23_pi2 t f) π₁ (Set.Icc (0 : ℝ) 1) ∧
      Set.EqOn (example_6_23_pi2 t f) π₂ (Set.Icc (0 : ℝ) 1) := by
  have hft : 1 / 2 + t ≤ f := by
    linarith
  let α : ℝ := pi2LeftBreakpoint t f
  let β : ℝ := pi2MiddleLeftBreakpoint t f
  let γ : ℝ := pi2MiddleRightBreakpoint t f
  have hleft := unshifted_midpointComponents_eqOn_leftCell ht hft hf hπ₁ hπ₂ hmid
  have hcentral := unshifted_midpointComponents_eqOn_centralCell ht hstrong hf hπ₁ hπ₂ hmid
  have hremaining := unshifted_midpointComponents_eqOn_remainingCells ht hstrong hf hπ₁ hπ₂ hmid
  constructor
  · intro u hu
    by_cases hu_left : u ≤ α
    · exact hleft.1 ⟨hu.1, hu_left⟩
    · by_cases hu_desc : u ≤ β
      · exact hremaining.1 ⟨(lt_of_not_ge hu_left).le, hu_desc⟩
      · by_cases hu_central : u ≤ γ
        · exact hcentral.1 ⟨(lt_of_not_ge hu_desc).le, hu_central⟩
        · exact hremaining.2.2.1 ⟨le_of_not_ge hu_central, hu.2⟩
  · intro u hu
    by_cases hu_left : u ≤ α
    · exact hleft.2 ⟨hu.1, hu_left⟩
    · by_cases hu_desc : u ≤ β
      · exact hremaining.2.1 ⟨(lt_of_not_ge hu_left).le, hu_desc⟩
      · by_cases hu_central : u ≤ γ
        · exact hcentral.2 ⟨(lt_of_not_ge hu_desc).le, hu_central⟩
        · exact hremaining.2.2.2 ⟨le_of_not_ge hu_central, hu.2⟩

/-- For `0 < t`, `2 / 3 + t ≤ f`, and `f < 1`, the unshifted four-piece function is extreme for
the scalar pure integer infinite relaxation at shift `f`. -/
theorem unshifted_isExtreme
    {t f : ℝ} (ht : 0 < t) (hstrong : 2 / 3 + t ≤ f) (hf : f < 1) :
    pure_integer_extreme_valid_function_on_R f
      (example_6_23_pi2 t f) := by
  have hft : 1 / 2 + t ≤ f := by
    linarith [hstrong]
  have hminimal := unshifted_isMinimal ht hft hf
  refine
    { nonneg := hminimal.nonneg
      one_le_sum := hminimal.one_le_sum
      eq_of_eq_midpoint := ?_ }
  intro π₁Vec π₂Vec hπ₁Vec hπ₂Vec hmidVec
  let π₁ : ℝ → ℝ := fun r ↦ π₁Vec (fun _ : Fin 1 ↦ r)
  let π₂ : ℝ → ℝ := fun r ↦ π₂Vec (fun _ : Fin 1 ↦ r)
  have hπ₁_vec_eq : π₁Vec = fun r : Fin 1 → ℝ ↦ π₁ (r 0) := by
    -- Scalarize the first component once, using that `Fin 1` has only coordinate `0`.
    ext r
    change π₁Vec r = π₁Vec (fun _ : Fin 1 ↦ r 0)
    have hr : r = fun _ : Fin 1 ↦ r 0 := by
      ext i
      fin_cases i
      rfl
    rw [hr]
  have hπ₂_vec_eq : π₂Vec = fun r : Fin 1 → ℝ ↦ π₂ (r 0) := by
    -- Apply the same scalarization to the second component.
    ext r
    change π₂Vec r = π₂Vec (fun _ : Fin 1 ↦ r 0)
    have hr : r = fun _ : Fin 1 ↦ r 0 := by
      ext i
      fin_cases i
      rfl
    rw [hr]
  have hπ₁ : pure_integer_valid_function_on_R f π₁ := by
    change pure_integer_valid_function (fun _ : Fin 1 ↦ f)
      (fun r : Fin 1 → ℝ ↦ π₁ (r 0))
    simpa [hπ₁_vec_eq] using hπ₁Vec
  have hπ₂ : pure_integer_valid_function_on_R f π₂ := by
    change pure_integer_valid_function (fun _ : Fin 1 ↦ f)
      (fun r : Fin 1 → ℝ ↦ π₂ (r 0))
    simpa [hπ₂_vec_eq] using hπ₂Vec
  have hmid :
      example_6_23_pi2 t f = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂ := by
    -- Evaluate the vector midpoint identity on constant one-dimensional vectors.
    ext r
    have hpoint := congrFun hmidVec (fun _ : Fin 1 ↦ r)
    simpa [π₁, π₂, Pi.add_apply, Pi.smul_apply] using hpoint
  have hunit := unshifted_midpointComponents_eqOn_unitInterval ht hstrong hf hπ₁ hπ₂ hmid
  rcases midpointComponentsAreMinimalValidFunctionOnR hminimal hπ₁ hπ₂ hmid with
    ⟨hπ₁_min, hπ₂_min⟩
  rcases pureIntegerMinimalValidFunctionOnR_periodicEndpoints hminimal with
    ⟨hsource_periodic, _, _, _, _⟩
  rcases pureIntegerMinimalValidFunctionOnR_periodicEndpoints hπ₁_min with
    ⟨hπ₁_periodic, _, _, _, _⟩
  rcases pureIntegerMinimalValidFunctionOnR_periodicEndpoints hπ₂_min with
    ⟨hπ₂_periodic, _, _, _, _⟩
  have hEq₁ : example_6_23_pi2 t f = π₁ :=
    eq_of_eqOn_unitInterval_of_onePeriodic hsource_periodic hπ₁_periodic hunit.1
  have hEq₂ : example_6_23_pi2 t f = π₂ :=
    eq_of_eqOn_unitInterval_of_onePeriodic hsource_periodic hπ₂_periodic hunit.2
  constructor
  · ext r
    simpa [hπ₁_vec_eq] using congrFun hEq₁ (r 0)
  · ext r
    simpa [hπ₂_vec_eq] using congrFun hEq₂ (r 0)

/-- The unshifted four-piece function is extreme for the scalar pure integer infinite relaxation
when the strong parameter inequalities are available as facts. -/
instance instIsExtremeUnshifted
    {t f : ℝ} [ht : Fact (0 < t)] [hstrong : Fact (2 / 3 + t ≤ f)] [hf : Fact (f < 1)] :
    pure_integer_extreme_valid_function_on_R f
      (example_6_23_pi2 t f) :=
  unshifted_isExtreme ht.out hstrong.out hf.out

end FourPiecePeriodic
