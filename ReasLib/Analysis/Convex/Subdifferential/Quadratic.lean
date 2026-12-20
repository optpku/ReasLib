/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EuclideanSubdifferential
public import ReasLib.Data.Real.Positive
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subdifferential of a linear term plus a centered quadratic

The function `y ↦ ⟪c, y⟫ + ‖y - yₖ‖² / (2ρ)` is finite everywhere for
`ρ > 0`. Its increment is the linearization plus `‖z - y‖² / (2ρ)` for
a step from `y` to `z`. Its Euclidean subdifferential at `y` is the
singleton containing `c + (1 / ρ) • (y - yₖ)`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 15.
-/

public section

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- A linear functional plus a positive multiple of a centered squared norm is finite everywhere
when viewed as an extended-real-valued function. -/
lemma finite_domain_linear_quadratic_tether_eq_univ
    (ρ : PosReal) (c yk : Y) :
    finite_domain
      (fun y : Y ↦
        ((inner ℝ c y : ℝ) : EReal) +
          ((((1 / (2 * (ρ : ℝ)) : ℝ) * ‖y - yk‖ ^ (2 : ℕ)) : ℝ) : EReal)) =
      Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  apply mem_finite_domain_iff_exists_real.mpr
  exact ⟨_, (EReal.coe_add _ _).symm⟩

/-- The increment of a linear functional plus a centered squared norm with coefficient
`1 / (2 * ρ)` is its linearization plus the squared displacement with the same coefficient. -/
lemma linear_quadratic_tether_increment
    (ρ : PosReal) (c yk y y' : Y) :
    inner ℝ c y' + (1 / (2 * (ρ : ℝ))) * ‖y' - yk‖ ^ (2 : ℕ) =
      (inner ℝ c y + (1 / (2 * (ρ : ℝ))) * ‖y - yk‖ ^ (2 : ℕ)) +
        inner ℝ (c + (1 / (ρ : ℝ)) • (y - yk)) (y' - y) +
          (1 / (2 * (ρ : ℝ))) * ‖y' - y‖ ^ (2 : ℕ) := by
  -- Expand `y'` around `y` and complete the square for the quadratic tether.
  have hy' : y' = y + (y' - y) := by abel
  have hdisp : y + (y' - y) - yk = (y - yk) + (y' - y) := by abel
  have hsub : y + (y' - y) - y = y' - y := by abel
  rw [hy', hdisp, inner_add_right, norm_add_sq_real, inner_add_left,
    real_inner_smul_left]
  rw [hsub]
  ring_nf

/-- The Euclidean subdifferential of a linear functional plus a centered squared norm with
coefficient `1 / (2 * ρ)` is the singleton `{c + (1 / ρ) • (y - yk)}`. -/
lemma euclideanSubdifferential_linear_quadratic_tether_eq_singleton
    (ρ : PosReal) (c yk y : Y) :
    euclideanSubdifferential
      (fun y' : Y ↦
        ((inner ℝ c y' : ℝ) : EReal) +
          ((((1 / (2 * (ρ : ℝ)) : ℝ) * ‖y' - yk‖ ^ (2 : ℕ)) : ℝ) : EReal))
      y =
      {c + (1 / (ρ : ℝ)) • (y - yk)} := by
  let ψ : Y → ℝ := fun y' ↦ inner ℝ c y' + (1 / (2 * (ρ : ℝ))) * ‖y' - yk‖ ^ (2 : ℕ)
  let g : Y := c + (1 / (ρ : ℝ)) • (y - yk)
  have hg_mem :
      g ∈ euclideanSubdifferential (fun y' : Y ↦ ((ψ y' : ℝ) : EReal)) y := by
    -- The increment formula leaves a nonnegative quadratic remainder, so `g` is a subgradient.
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential, mem_subdifferential,
      is_subgradient_at_coe_iff]
    intro y'
    have hinc := linear_quadratic_tether_increment (ρ := ρ) c yk y y'
    have hnonneg : 0 ≤ (1 / (2 * (ρ : ℝ))) * ‖y' - y‖ ^ (2 : ℕ) := by
      have hρ_pos : 0 < (ρ : ℝ) := ρ.2
      have hcoeff : 0 ≤ (1 / (2 * (ρ : ℝ))) := by positivity
      have hsq : 0 ≤ ‖y' - y‖ ^ (2 : ℕ) := by positivity
      nlinarith
    have hrew :
        ψ y' =
          ψ y + inner ℝ g (y' - y) +
            (1 / (2 * (ρ : ℝ))) * ‖y' - y‖ ^ (2 : ℕ) := by
      simpa [ψ, g] using hinc
    calc
      ψ y' = ψ y + inner ℝ g (y' - y) +
          (1 / (2 * (ρ : ℝ))) * ‖y' - y‖ ^ (2 : ℕ) := hrew
      _ ≥ ψ y + inner ℝ g (y' - y) := by linarith
  have hg_unique :
      ∀ z ∈ euclideanSubdifferential (fun y' : Y ↦ ((ψ y' : ℝ) : EReal)) y, z = g := by
    intro z hz
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential, mem_subdifferential,
      is_subgradient_at_coe_iff] at hz
    let d : Y := z - g
    have hsub := hz (y + (ρ : ℝ) • d)
    have hinc := linear_quadratic_tether_increment (ρ := ρ) c yk y (y + (ρ : ℝ) • d)
    have hρ_pos : 0 < (ρ : ℝ) := ρ.2
    have hstep :
        ψ (y + (ρ : ℝ) • d) =
          ψ y + inner ℝ g ((ρ : ℝ) • d) + ((ρ : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := by
      calc
        ψ (y + (ρ : ℝ) • d) =
            ψ y + inner ℝ g ((ρ : ℝ) • d) +
              (1 / (2 * (ρ : ℝ))) * ‖(ρ : ℝ) • d‖ ^ (2 : ℕ) := by
                simpa [ψ, g, d] using hinc
        _ = ψ y + inner ℝ g ((ρ : ℝ) • d) + ((ρ : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := by
          have hρ_nonneg : 0 ≤ (ρ : ℝ) := le_of_lt hρ_pos
          have hρ_ne : (ρ : ℝ) ≠ 0 := ne_of_gt hρ_pos
          simp [norm_smul, Real.norm_of_nonneg hρ_nonneg]
          field_simp [hρ_ne]
    have hsub' : ψ y + (ρ : ℝ) * inner ℝ z d ≤ ψ (y + (ρ : ℝ) • d) := by
      simpa [InnerProductSpace.toDualMap_apply_apply, real_inner_smul_right] using hsub
    have hstep' :
        ψ (y + (ρ : ℝ) • d) =
          ψ y + (ρ : ℝ) * inner ℝ g d + ((ρ : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := by
      simpa [real_inner_smul_right] using hstep
    have hreal :
        (ρ : ℝ) * inner ℝ z d ≤
          (ρ : ℝ) * inner ℝ g d + ((ρ : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := by
      linarith [hsub', hstep']
    have hinner :
        (ρ : ℝ) * inner ℝ z d =
          (ρ : ℝ) * inner ℝ g d + (ρ : ℝ) * ‖d‖ ^ (2 : ℕ) := by
      -- Testing the subgradient inequality along `d = z - g` isolates the norm square of `d`.
      have hsplit : inner ℝ z d = inner ℝ g d + ‖d‖ ^ (2 : ℕ) := by
        have hz_eq : z = g + d := by
          dsimp [d]
          abel
        rw [hz_eq, inner_add_left, real_inner_self_eq_norm_sq]
      rw [hsplit]
      ring
    have hle : (ρ : ℝ) * ‖d‖ ^ (2 : ℕ) ≤ ((ρ : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := by
      linarith [hreal, hinner]
    have hsq_zero : ‖d‖ ^ (2 : ℕ) = 0 := by
      have hρhalf : 0 < (ρ : ℝ) / 2 := by nlinarith
      have hsq_nonneg : 0 ≤ ‖d‖ ^ (2 : ℕ) := by positivity
      nlinarith [hle, hρhalf, hsq_nonneg]
    have hd_norm : ‖d‖ = 0 := by
      have hsq_nonneg : 0 ≤ ‖d‖ := norm_nonneg d
      nlinarith [hsq_zero, hsq_nonneg]
    have hd : d = 0 := norm_eq_zero.mp hd_norm
    simpa [d] using sub_eq_zero.mp hd
  ext z
  constructor
  · intro hz
    rw [Set.mem_singleton_iff]
    exact hg_unique z hz
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    simpa [ψ, g, hz, EReal.coe_add] using hg_mem

end
