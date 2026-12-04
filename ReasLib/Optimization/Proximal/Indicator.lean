/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Optimization.Proximal.Basic
public import ReasLib.Optimization.Proximal.Defs
public import ReasLib.Analysis.Real.Interval
public import Mathlib.Analysis.Normed.Group.Real

public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Normed.Projection
public import ReasLib.Data.Real.Positive
public import ReasLib.Analysis.InnerProductSpace.MetricProjection

/-! # Proximal mappings of indicator functions

The proximal mapping of the extended indicator of a nonempty set is its set-valued
metric projection. For nonempty closed convex subsets of complete real inner-product spaces,
positive scaling of the indicator leaves the proximal mapping equal to the singleton metric
projection. Indicators of nonnegative real intervals give explicit clamp formulas.
-/

@[expose] public section

noncomputable section

/-- For a finite extended nonnegative endpoint η, the conditions `0 ≤ y` and `(y : EReal) ≤ η` are equivalent to membership in the real interval `[0, η.toReal]`. -/
example
    (eta : ENNReal) (hfin : eta ≠ ⊤) (y : ℝ) :
    (0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)) ↔ y ∈ Set.Icc 0 eta.toReal := by
  constructor
  · intro hy
    refine ⟨hy.1, ?_⟩
    rw [← EReal.coe_ennreal_toReal hfin] at hy
    exact EReal.coe_le_coe_iff.mp hy.2
  · intro hy
    refine ⟨hy.1, ?_⟩
    rw [← EReal.coe_ennreal_toReal hfin]
    exact_mod_cast hy.2

/-- The proximal mapping of the indicator of `[0, η]` is the singleton given by the clamp `min (max x 0) η.toReal` for finite η and by `max x 0` for infinite η. -/
theorem prox_nonnegative_interval_indicator_eq_singleton (eta : ENNReal) (x : ℝ) :
    prox[extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)}] x =
      {if htop : eta = ⊤ then max x 0 else min (max x 0) eta.toReal} := by
  by_cases htop : eta = ⊤
  · subst eta
    let c := max x 0
    have hc_nonneg : 0 ≤ c := by
      exact le_max_right x 0
    have hsingle : prox[extendedIndicator {y : ℝ | 0 ≤ y}] x = {max x 0} := by
      have hc_value :
          proximal_objective (extendedIndicator {y : ℝ | 0 ≤ y}) x c =
            ((((1 / 2 : ℝ) * (c - x) ^ 2 : ℝ)) : EReal) := by
        -- On the ray branch, the indicator vanishes exactly at nonnegative points.
        simp [proximal_objective_apply, extendedIndicator, c, hc_nonneg]
      have hc_mem : c ∈ prox[extendedIndicator {y : ℝ | 0 ≤ y}] x := by
        rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
        intro u
        by_cases hu : 0 ≤ u
        · have hu_value :
              proximal_objective (extendedIndicator {y : ℝ | 0 ≤ y}) x u =
                ((((1 / 2 : ℝ) * (u - x) ^ 2 : ℝ)) : EReal) := by
            simp [proximal_objective_apply, extendedIndicator, hu]
          have hmain : (1 / 2 : ℝ) * (c - x) ^ 2 ≤ (1 / 2 : ℝ) * (u - x) ^ 2 := by
            have hgap : (c - x) ^ 2 ≤ (u - x) ^ 2 := by
              simpa [c] using nonnegative_ray_projection_gap x u hu
            exact mul_le_mul_of_nonneg_left hgap (by norm_num)
          rw [hc_value, hu_value]
          exact_mod_cast hmain
        · have htop_obj :
              proximal_objective (extendedIndicator {y : ℝ | 0 ≤ y}) x u = ⊤ := by
            calc
              proximal_objective (extendedIndicator {y : ℝ | 0 ≤ y}) x u
                  = ⊤ + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
                      simp [proximal_objective_apply, extendedIndicator, hu]
              _ = ⊤ := by
                    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
          rw [htop_obj]
          simp
      refine Set.eq_singleton_iff_unique_mem.2 ?_
      constructor
      · simpa [c] using hc_mem
      · intro y hy
        rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hy
        rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hc_mem
        have hy_le :
            proximal_objective (extendedIndicator {y : ℝ | 0 ≤ y}) x y ≤
              proximal_objective (extendedIndicator {y : ℝ | 0 ≤ y}) x c := hy c
        have hc_le :
            proximal_objective (extendedIndicator {y : ℝ | 0 ≤ y}) x c ≤
              proximal_objective (extendedIndicator {y : ℝ | 0 ≤ y}) x y := hc_mem y
        have hc_finite :
            proximal_objective (extendedIndicator {y : ℝ | 0 ≤ y}) x c < ⊤ := by
          rw [hc_value]
          exact EReal.coe_lt_top _
        have hy_nonneg : 0 ≤ y := by
          by_contra hy_neg
          have htop_obj :
              proximal_objective (extendedIndicator {y : ℝ | 0 ≤ y}) x y = ⊤ := by
            calc
              proximal_objective (extendedIndicator {y : ℝ | 0 ≤ y}) x y
                  = ⊤ + ((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
                      simp [proximal_objective_apply, extendedIndicator, hy_neg]
              _ = ⊤ := by
                    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
          rw [htop_obj] at hy_le
          exact (not_le_of_gt hc_finite) hy_le
        have hy_value :
            proximal_objective (extendedIndicator {y : ℝ | 0 ≤ y}) x y =
              ((((1 / 2 : ℝ) * (y - x) ^ 2 : ℝ)) : EReal) := by
          simp [proximal_objective_apply, extendedIndicator, hy_nonneg]
        have hsqhalf :
            (1 / 2 : ℝ) * (y - x) ^ 2 = (1 / 2 : ℝ) * (c - x) ^ 2 := by
          rw [hy_value, hc_value] at hy_le hc_le
          exact_mod_cast le_antisymm hy_le hc_le
        have hsq : (y - x) ^ 2 = (c - x) ^ 2 := by
          nlinarith [hsqhalf]
        have hy_eq : y = c := by
          simpa [c] using nonnegative_ray_projection_eq_of_sq_eq x y hy_nonneg hsq
        simpa [c] using hy_eq
    simpa using hsingle
  · let c : ℝ := ((Set.projIcc 0 eta.toReal (by positivity) x : Set.Icc 0 eta.toReal) : ℝ)
    have hc_mem_Icc : c ∈ Set.Icc 0 eta.toReal := by
      simpa [c] using (Set.projIcc 0 eta.toReal (by positivity) x).property
    have hc_feasible : 0 ≤ c ∧ (c : EReal) ≤ (eta : EReal) := by
      exact (nonnegative_interval_mem_iff_mem_Icc_toReal eta htop c).2 hc_mem_Icc
    have hc_value :
        proximal_objective
            (extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)}) x c =
          ((((1 / 2 : ℝ) * (c - x) ^ 2 : ℝ)) : EReal) := by
      -- On the finite interval branch, the indicator vanishes exactly on `[0, η.toReal]`.
      simp [proximal_objective_apply, extendedIndicator, hc_feasible]
    have hc_mem :
        c ∈ prox[extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)}] x := by
      rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
      intro u
      by_cases hu_feasible : 0 ≤ u ∧ (u : EReal) ≤ (eta : EReal)
      · have hu_Icc : u ∈ Set.Icc 0 eta.toReal := by
          exact (nonnegative_interval_mem_iff_mem_Icc_toReal eta htop u).1 hu_feasible
        have hu_value :
            proximal_objective
                (extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)}) x u =
              ((((1 / 2 : ℝ) * (u - x) ^ 2 : ℝ)) : EReal) := by
          simp [proximal_objective_apply, extendedIndicator, hu_feasible]
        have hmain : (1 / 2 : ℝ) * (c - x) ^ 2 ≤ (1 / 2 : ℝ) * (u - x) ^ 2 := by
          have hgap : (c - x) ^ 2 ≤ (u - x) ^ 2 := by
            simpa [c] using
              nonnegative_interval_projection_gap eta.toReal x u ENNReal.toReal_nonneg hu_Icc
          exact mul_le_mul_of_nonneg_left hgap (by norm_num)
        rw [hc_value, hu_value]
        exact_mod_cast hmain
      · have htop_obj :
            proximal_objective
                (extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)}) x u = ⊤ := by
          calc
            proximal_objective
                (extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)}) x u
                = ⊤ + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
                    simp [proximal_objective_apply, extendedIndicator, hu_feasible]
            _ = ⊤ := by
                  rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        rw [htop_obj]
        simp
    have hc_target : c = min (max x 0) eta.toReal := by
      -- The interval projection rewrites to the usual clamp formula.
      calc
        c = max 0 (min eta.toReal x) := by
          rw [show c = ((Set.projIcc 0 eta.toReal (by positivity) x : Set.Icc 0 eta.toReal) : ℝ) by
            rfl]
          rw [Set.coe_projIcc]
        _ = min (max 0 eta.toReal) (max 0 x) := by
          rw [max_min_distrib_left]
        _ = min eta.toReal (max 0 x) := by
          rw [max_eq_right ENNReal.toReal_nonneg]
        _ = min (max x 0) eta.toReal := by
          rw [max_comm, min_comm]
    refine Set.eq_singleton_iff_unique_mem.2 ?_
    constructor
    · simpa [htop, hc_target] using hc_mem
    · intro y hy
      rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hy
      rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hc_mem
      have hy_le :
          proximal_objective
              (extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)}) x y ≤
            proximal_objective
              (extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)}) x c := hy c
      have hc_le :
          proximal_objective
              (extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)}) x c ≤
            proximal_objective
              (extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)}) x y := hc_mem y
      have hc_finite :
          proximal_objective
              (extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)}) x c < ⊤ := by
        rw [hc_value]
        exact EReal.coe_lt_top _
      have hy_feasible : 0 ≤ y ∧ (y : EReal) ≤ (eta : EReal) := by
        by_contra hy_not_feasible
        have htop_obj :
            proximal_objective
                (extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)}) x y = ⊤ := by
          calc
            proximal_objective
                (extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)}) x y
                = ⊤ + ((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
                    simp [proximal_objective_apply, extendedIndicator, hy_not_feasible]
            _ = ⊤ := by
                  rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        rw [htop_obj] at hy_le
        exact (not_le_of_gt hc_finite) hy_le
      have hy_Icc : y ∈ Set.Icc 0 eta.toReal := by
        exact (nonnegative_interval_mem_iff_mem_Icc_toReal eta htop y).1 hy_feasible
      have hy_value :
          proximal_objective
              (extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)}) x y =
            ((((1 / 2 : ℝ) * (y - x) ^ 2 : ℝ)) : EReal) := by
        simp [proximal_objective_apply, extendedIndicator, hy_feasible]
      have hsqhalf :
          (1 / 2 : ℝ) * (y - x) ^ 2 = (1 / 2 : ℝ) * (c - x) ^ 2 := by
        rw [hy_value, hc_value] at hy_le hc_le
        exact_mod_cast le_antisymm hy_le hc_le
      have hsq : (y - x) ^ 2 = (c - x) ^ 2 := by
        nlinarith [hsqhalf]
      have hy_eq : y = c := by
        simpa [c] using
          nonnegative_interval_projection_eq_of_sq_eq
            eta.toReal x y ENNReal.toReal_nonneg hy_Icc hsq
      simpa [htop, hc_target] using hy_eq

@[expose] public section

section

noncomputable section

section NormedGroup
universe u
variable {E : Type u} [NormedAddCommGroup E]

-- Proof sketch: unfold `prox[extendedIndicator C] x` and `extendedIndicator`. On `C`, the
-- proximal objective reduces to `(1 / 2) ‖y - x‖^2`, while outside `C` it is `⊤`, so its
-- minimizers are exactly the minimizers of `y ↦ ‖y - x‖^2` on `C`. Because `t ↦ t^2` is strictly
-- increasing on `[0, ∞)`, these are the same as the minimizers of `y ↦ ‖y - x‖` on `C`, namely
-- the points of `P[C] x`.
/-- The proximal mapping of the extended indicator of a nonempty set in a normed additive
commutative group is its set-valued metric projection. -/
theorem source0_prox_extendedIndicator_eq_projection_mapping (C : Set E) (hC : C.Nonempty) (x : E) :
    prox[extendedIndicator C] x = P[C] x := by
  ext y
  rw [mem_proximal_mapping_iff, mem_projection_mapping_iff, isMinOn_univ_iff]
  constructor
  · intro hy
    rcases hC with ⟨z, hz⟩
    have hyC : y ∈ C := by
      by_contra hyC
      have hyz : proximal_objective (extendedIndicator C) x y ≤
          proximal_objective (extendedIndicator C) x z := hy z
      have hytop : proximal_objective (extendedIndicator C) x y = ⊤ := by
        calc
          proximal_objective (extendedIndicator C) x y =
              (⊤ : EReal) + (((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ)) : EReal) := by
                simp [proximal_objective, extendedIndicator, hyC]
          _ = ⊤ := EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
      have hzcoe : proximal_objective (extendedIndicator C) x z =
          ((((1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
        simp [proximal_objective, extendedIndicator, hz]
      rw [hytop, hzcoe] at hyz
      have hnot : ¬ ((⊤ : EReal) ≤ ((((1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ)) : ℝ) : EReal)) := by
        simpa [top_le_iff] using
          (EReal.coe_ne_top (((1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ))))
      exact (hnot hyz).elim
    refine ⟨hyC, ?_⟩
    rw [isMinOn_iff]
    intro v hv
    have hyv :
        proximal_objective (extendedIndicator C) x y ≤
          proximal_objective (extendedIndicator C) x v :=
      hy v
    have hyv' : ((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ) : EReal) ≤
        ((((1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
      simpa [proximal_objective, extendedIndicator, hyC, hv] using hyv
    have hyv'' : (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ) := by
      exact_mod_cast hyv'
    have hsq : ‖y - x‖ ^ (2 : ℕ) ≤ ‖v - x‖ ^ (2 : ℕ) := by
      exact le_of_mul_le_mul_left hyv'' (by norm_num)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · rintro ⟨hyC, hy⟩
    rw [isMinOn_iff] at hy
    intro v
    by_cases hv : v ∈ C
    · have hyv : ‖y - x‖ ≤ ‖v - x‖ := hy v hv
      have hsq : ‖y - x‖ ^ (2 : ℕ) ≤ ‖v - x‖ ^ (2 : ℕ) := by
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hyv
      have hscale : (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ) := by
        exact mul_le_mul_of_nonneg_left hsq (by norm_num)
      have hscale' : ((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ) : EReal) ≤
          ((((1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
        exact_mod_cast hscale
      simpa [proximal_objective, extendedIndicator, hyC, hv] using hscale'
    · have hvtop : proximal_objective (extendedIndicator C) x v = ⊤ := by
        calc
          proximal_objective (extendedIndicator C) x v =
              (⊤ : EReal) + (((((1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ)) : ℝ)) : EReal) := by
                simp [proximal_objective, extendedIndicator, hv]
          _ = ⊤ := EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
      rw [hvtop]
      exact le_top

end NormedGroup

/- The proximal mapping of the indicator of `[0, η]` is the singleton given by the clamp `min (max x 0) η.toReal` for finite η and by `max x 0` for infinite η. -/

section
universe u
variable {E : Type u} [NormedAddCommGroup E]

/-- For a nonempty set `C` in a normed additive commutative group, the proximal mapping of
its extended indicator is the set-valued projection mapping. -/
theorem prox_extendedIndicator_eq_projection_mapping (C : Set E) (hC : C.Nonempty) (x : E) :
    prox[extendedIndicator C] x = P[C] x := by
  ext y
  rw [mem_proximal_mapping_iff, mem_projection_mapping_iff, isMinOn_univ_iff]
  constructor
  · intro hy
    rcases hC with ⟨z, hz⟩
    have hyC : y ∈ C := by
      by_contra hyC
      have hyz : proximal_objective (extendedIndicator C) x y ≤
          proximal_objective (extendedIndicator C) x z := hy z
      have hytop : proximal_objective (extendedIndicator C) x y = ⊤ := by
        calc
          proximal_objective (extendedIndicator C) x y =
              (⊤ : EReal) + (((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ)) : EReal) := by
                simp [proximal_objective, extendedIndicator, hyC]
          _ = ⊤ := EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
      have hzcoe : proximal_objective (extendedIndicator C) x z =
          ((((1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
        simp [proximal_objective, extendedIndicator, hz]
      rw [hytop, hzcoe] at hyz
      have hnot : ¬ ((⊤ : EReal) ≤ ((((1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ)) : ℝ) : EReal)) := by
        simpa [top_le_iff] using
          (EReal.coe_ne_top (((1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ))))
      exact (hnot hyz).elim
    refine ⟨hyC, ?_⟩
    rw [isMinOn_iff]
    intro v hv
    have hyv :
        proximal_objective (extendedIndicator C) x y ≤
          proximal_objective (extendedIndicator C) x v :=
      hy v
    have hyv' : ((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ) : EReal) ≤
        ((((1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
      simpa [proximal_objective, extendedIndicator, hyC, hv] using hyv
    have hyv'' : (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ) := by
      exact_mod_cast hyv'
    have hsq : ‖y - x‖ ^ (2 : ℕ) ≤ ‖v - x‖ ^ (2 : ℕ) := by
      exact le_of_mul_le_mul_left hyv'' (by norm_num)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · rintro ⟨hyC, hy⟩
    rw [isMinOn_iff] at hy
    intro v
    by_cases hv : v ∈ C
    · have hyv : ‖y - x‖ ≤ ‖v - x‖ := hy v hv
      have hsq : ‖y - x‖ ^ (2 : ℕ) ≤ ‖v - x‖ ^ (2 : ℕ) := by
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hyv
      have hscale : (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ) := by
        exact mul_le_mul_of_nonneg_left hsq (by norm_num)
      have hscale' : ((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ) : EReal) ≤
          ((((1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
        exact_mod_cast hscale
      simpa [proximal_objective, extendedIndicator, hyC, hv] using hscale'
    · have hvtop : proximal_objective (extendedIndicator C) x v = ⊤ := by
        calc
          proximal_objective (extendedIndicator C) x v =
              (⊤ : EReal) + (((((1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ)) : ℝ)) : EReal) := by
                simp [proximal_objective, extendedIndicator, hv]
          _ = ⊤ := EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
      rw [hvtop]
      exact le_top

end

section ScaledIndicator

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (C : Set E)

/-- For a nonempty closed convex set, the proximal mapping of any positive scaling of `δ_ C` is
the singleton containing the metric projection `P_C(x)`. -/
theorem prox_scaledExtendedIndicator_eq_singleton_metricProjection
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (μ : PosReal) (x : E) :
    prox[((μ : EReal) • δ_ C)] x = {projectionPoint C hC_nonempty hC_closed hC_convex x} := by
  rw [smul_extendedIndicator_eq C μ, prox_extendedIndicator_eq_projection_mapping C hC_nonempty x,
    projection_mapping_eq_singleton_of_nonempty_closed_convex
      C hC_nonempty hC_closed hC_convex x]

end ScaledIndicator
