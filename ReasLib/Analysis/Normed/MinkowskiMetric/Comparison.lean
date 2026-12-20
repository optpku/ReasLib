/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Ball
public import ReasLib.Analysis.MetricSpace.DistanceTopology
public import ReasLib.Analysis.Normed.Lp.PiLp
public import ReasLib.Analysis.Normed.MinkowskiMetric
import ReasLib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Comparison of Minkowski and Euclidean distances

Suppose the closed balls of a Minkowski metric are translates and dilates
of a bounded set containing zero in its interior. Enclosing the set between
two positive dilates of the Euclidean unit ball yields two-sided distance
bounds with reciprocal dilation factors. The Minkowski and Euclidean
distances then have the same open sets, closed sets, and Cauchy sequences.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 15.
-/

public section

open scoped Topology

/-- Bounds on `ρ` from the unit-ball sandwich and the ball formula. -/
lemma dist_bounds_of_ball_eq_and_unitBall_sandwich {n : ℕ}
    {C : Set (Fin n → ℝ)} {ρ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {α β : ℝ}
    (hαpos : 0 < α) (hβpos : 0 < β)
    (hCα : (fun x => α • x) '' piEuclideanUnitBall n ⊆ C)
    (hCβ : C ⊆ (fun x => β • x) '' piEuclideanUnitBall n)
    (hρdiag : ∀ x, ρ x x = 0)
    (hρpos : ∀ x y, x ≠ y → 0 < ρ x y)
    (hball : ∀ x ε, 0 < ε → {y | ρ x y ≤ ε} = (fun c => x + ε • c) '' C) :
    ∀ x y : Fin n → ℝ,
      β⁻¹ * l2Distance n x y ≤ ρ x y ∧ ρ x y ≤ α⁻¹ * l2Distance n x y := by
  intro x y
  by_cases hxy : x = y
  · subst hxy
    simp [l2Distance_eq_sqrt_dotProduct, hρdiag]
  · have hρpos' : 0 < ρ x y := hρpos x y hxy
    have hdist_pos : 0 < l2Distance n x y := by
      have hnonneg : 0 ≤ dotProduct (x - y) (x - y) :=
        dotProduct_self_nonneg (v := x - y)
      have hne : dotProduct (x - y) (x - y) ≠ 0 := by
        intro hzero
        have hxy' : x - y = 0 := (dotProduct_self_eq_zero (v := x - y)).1 hzero
        exact hxy (sub_eq_zero.mp hxy')
      have hpos : 0 < dotProduct (x - y) (x - y) :=
        lt_of_le_of_ne hnonneg (Ne.symm hne)
      rw [l2Distance_eq_sqrt_dotProduct]
      exact Real.sqrt_pos.mpr hpos
    -- upper bound
    have hupper : ρ x y ≤ α⁻¹ * l2Distance n x y := by
      rcases exists_unitBall_smul_eq (n := n) (x := x - y) with ⟨b, hbB, hbEq⟩
      have hbEq' : x - y = l2Distance n x y • b := by
        simpa [l2Distance_eq_sqrt_dotProduct] using hbEq
      have hbBneg : -b ∈ piEuclideanUnitBall n := by
        have hbB' : Real.sqrt (dotProduct b b) ≤ (1 : ℝ) := by
          simpa [piEuclideanUnitBall] using hbB
        have : Real.sqrt (dotProduct (-b) (-b)) ≤ (1 : ℝ) := by
          simpa [dotProduct] using hbB'
        simpa [piEuclideanUnitBall] using this
      have hcC : (-α) • b ∈ C := by
        have : α • (-b) ∈ C := hCα ⟨-b, hbBneg, rfl⟩
        simpa [smul_neg, neg_smul] using this
      set ε : ℝ := α⁻¹ * l2Distance n x y
      have hεpos : 0 < ε := by
        have hαinv : 0 < α⁻¹ := inv_pos.mpr hαpos
        have : 0 < α⁻¹ * l2Distance n x y := mul_pos hαinv hdist_pos
        simpa [ε] using this
      have hy : y = x + ε • ((-α) • b) := by
        have hscale : ε • ((-α) • b) = -(l2Distance n x y) • b := by
          have hαne : α ≠ 0 := ne_of_gt hαpos
          calc
            ε • ((-α) • b) = (ε * -α) • b := by simp [smul_smul]
            _ = (-(l2Distance n x y)) • b := by
              simp [ε, hαne, mul_comm]
        calc
          y = x - (x - y) := by abel
          _ = x + (-(l2Distance n x y) • b) := by
            simp [hbEq', sub_eq_add_neg]
          _ = x + ε • ((-α) • b) := by
            rw [hscale]
      have hyball : y ∈ {y | ρ x y ≤ ε} := by
        have : y ∈ (fun c => x + ε • c) '' C := ⟨(-α) • b, hcC, hy.symm⟩
        simpa [hball x ε hεpos] using this
      simpa [ε] using hyball
    -- lower bound
    have hlower : β⁻¹ * l2Distance n x y ≤ ρ x y := by
      have hyball : y ∈ {z | ρ x z ≤ ρ x y} := by simp
      have hball' : y ∈ (fun c => x + (ρ x y) • c) '' C := by
        have hball_symm :
            (fun c => x + (ρ x y) • c) '' C = {z | ρ x z ≤ ρ x y} :=
          (hball x (ρ x y) hρpos').symm
        rw [hball_symm]
        exact hyball
      rcases hball' with ⟨c, hcC, hcy⟩
      rcases hCβ hcC with ⟨b, hbB, hcb⟩
      have hbB' : Real.sqrt (dotProduct b b) ≤ (1 : ℝ) := by
        simpa [piEuclideanUnitBall] using hbB
      have hcy' : y - x = (ρ x y) • c := by
        calc
          y - x = x + (ρ x y) • c - x := by simp [hcy]
          _ = (ρ x y) • c := by abel
      have hxy' : x - y = -(ρ x y) • c := by
        calc
          x - y = -(y - x) := by abel
          _ = -(ρ x y) • c := by simp [hcy']
      have hcb' : c = β • b := hcb.symm
      have hdist_le : l2Distance n x y ≤ (ρ x y) * β := by
        have hscale : x - y = (-(ρ x y) * β) • b := by
          simp [hxy', hcb', smul_smul, mul_comm]
        have hdist_eq : l2Distance n x y = |-(ρ x y) * β| * Real.sqrt (dotProduct b b) := by
          have := piEuclideanNorm_smul (n := n) (r := (-(ρ x y) * β)) b
          simpa [l2Distance_eq_sqrt_dotProduct, hscale] using this
        have hpos : 0 < (ρ x y) * β := by nlinarith [hρpos', hβpos]
        have habs : |-(ρ x y) * β| = (ρ x y) * β := by
          simp [abs_neg, abs_of_pos hpos]
        calc
          l2Distance n x y = |-(ρ x y) * β| * Real.sqrt (dotProduct b b) := hdist_eq
          _ ≤ |-(ρ x y) * β| * 1 := by
            exact mul_le_mul_of_nonneg_left hbB' (abs_nonneg _)
          _ = (ρ x y) * β := by
            rw [habs]
            simp
      have hβnonneg : 0 ≤ β⁻¹ := by
        exact inv_nonneg.mpr (le_of_lt hβpos)
      have hmul : β⁻¹ * l2Distance n x y ≤ β⁻¹ * ((ρ x y) * β) :=
        mul_le_mul_of_nonneg_left hdist_le hβnonneg
      have hmul' : β⁻¹ * ((ρ x y) * β) = ρ x y := by
        field_simp [hβpos.ne']
      simpa [hmul'] using hmul
    exact ⟨hlower, hupper⟩

/-- For bounded `C` with `0 ∈ int C`, there exist `α, β > 0` such that
`α B ⊆ C ⊆ β B`, where `B` is the Euclidean unit ball.

Writing `d(x,y) = ‖x - y‖₂`, the associated Minkowski metric `ρ` satisfies the two-sided comparison
`α^{-1} d(x,y) ≥ ρ(x,y) ≥ β^{-1} d(x,y)` for all `x,y`.

Under the closed ball formula for `ρ`, the two distances induce the same open/closed sets and the same Cauchy sequences. -/
theorem MinkowskiMetricAxioms.exists_unitBall_sandwich_and_dist_equiv
    {n : ℕ} {C : Set (Fin n → ℝ)} {ρ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hρ : MinkowskiMetricAxioms ρ) (hC_bdd : Bornology.IsBounded C)
    (hC0 : (0 : Fin n → ℝ) ∈ interior C)
    (hball : ∀ x : Fin n → ℝ, ∀ ε : ℝ, 0 < ε → {y | ρ x y ≤ ε} = (fun c => x + ε • c) '' C) :
    ∃ α β : ℝ,
      0 < α ∧
        0 < β ∧
          ((fun x => α • x) '' piEuclideanUnitBall n ⊆ C) ∧
            (C ⊆ (fun x => β • x) '' piEuclideanUnitBall n) ∧
              (∀ x y : Fin n → ℝ,
                  β⁻¹ * l2Distance n x y ≤ ρ x y ∧ ρ x y ≤ α⁻¹ * l2Distance n x y) ∧
                (∀ s : Set (Fin n → ℝ),
                    IsOpenForDist ρ s ↔ IsOpenForDist (l2Distance n) s) ∧
                (∀ s : Set (Fin n → ℝ),
                    IsClosedForDist ρ s ↔ IsClosedForDist (l2Distance n) s) ∧
                    ∀ u : ℕ → Fin n → ℝ,
                      CauchySeqForDist ρ u ↔
                        CauchySeqForDist (l2Distance n) u := by
  have hmetric := hρ.1
  rcases exists_pos_smul_piEuclideanUnitBall_subset_of_zero_mem_interior (n := n) (C := C) hC0 with
    ⟨α, hαpos, hCα⟩
  rcases exists_pos_smul_piEuclideanUnitBall_superset_of_isBounded (n := n) (C := C) hC_bdd with
    ⟨β, hβpos, hCβ⟩
  have hbounds :
      ∀ x y : Fin n → ℝ,
        β⁻¹ * l2Distance n x y ≤ ρ x y ∧ ρ x y ≤ α⁻¹ * l2Distance n x y :=
    dist_bounds_of_ball_eq_and_unitBall_sandwich (n := n) (C := C) (ρ := ρ) (α := α) (β := β)
      hαpos hβpos hCα hCβ hmetric.self (fun _ _ hxy => hmetric.pos hxy) hball
  have htop :
      (∀ s : Set (Fin n → ℝ),
          IsOpenForDist ρ s ↔ IsOpenForDist (l2Distance n) s) ∧
        (∀ s : Set (Fin n → ℝ),
          IsClosedForDist ρ s ↔ IsClosedForDist (l2Distance n) s) ∧
          (∀ u : ℕ → Fin n → ℝ,
            CauchySeqForDist ρ u ↔
              CauchySeqForDist (l2Distance n) u) := by
    have hposβ : 0 < β⁻¹ := inv_pos.mpr hβpos
    have hposα : 0 < α⁻¹ := inv_pos.mpr hαpos
    exact
      isOpen_isClosed_cauchy_equiv_of_two_sided_bounds (α := Fin n → ℝ)
        (d₁ := l2Distance n) (d₂ := ρ)
        (c₁ := β⁻¹) (c₂ := α⁻¹) hposβ hposα hbounds
  refine ⟨α, β, hαpos, hβpos, hCα, hCβ, hbounds, ?_, ?_, ?_⟩
  · exact htop.1
  · exact htop.2.1
  · exact htop.2.2
