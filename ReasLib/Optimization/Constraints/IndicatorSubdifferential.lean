/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.IndicatorReformulation
public import ReasLib.Analysis.Convex.Subdifferential.Inequality
import ReasLib.Analysis.Convex.Distance
import ReasLib.Analysis.Convex.SubdifferentialSum
import ReasLib.Analysis.Convex.SubdifferentialExistence
import ReasLib.Optimization.Optimality.FritzJohn
import Mathlib.Tactic.Linarith

/-!
# Subdifferential of the indicator reformulation

A convex inequality program can be written as the sum of its real-valued
objective and the extended-real indicators of the zero sublevel sets of its
constraints. If those sets have a common relative interior point, the
algebraic subdifferential of this sum is the Minkowski sum of the objective
and indicator subdifferentials.

Under Slater's condition, the subdifferential is nonempty exactly at feasible
points. There it is the union of the Minkowski sums of the objective
subdifferential and the scaled constraint subdifferentials, over all
nonnegative multiplier vectors satisfying complementary slackness.
-/

public section

open scoped BigOperators Pointwise

namespace IndicatorReformulation

private theorem mem_interior_sublevel_of_lt
    {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {x : Fin n → ℝ} (hx : g x < 0) : x ∈ interior {y | g y ≤ 0} := by
  have hc : Continuous g := continuousOn_univ.mp (hg.continuousOn isOpen_univ)
  have hopen : IsOpen {y | g y < 0} := isOpen_lt hc continuous_const
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hopen.mem_nhds hx)
      (fun y hy => show g y ≤ 0 from le_of_lt (show g y < 0 from hy)))

/-- Strict feasibility places a point in the intrinsic interior of the zero sublevel set. -/
private theorem mem_intrinsicInterior_sublevel_of_lt
    {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {x : Fin n → ℝ} (hx : g x < 0) : x ∈ intrinsicInterior ℝ {y | g y ≤ 0} :=
  interior_subset_intrinsicInterior (mem_interior_sublevel_of_lt hg hx)

/-- A real-valued convex function on the full coordinate space has a supporting slope at every
point, including after coercion of its values to the extended reals. -/
private theorem coe_subgradientInequalitySet_nonempty
    {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : ConvexOn ℝ Set.univ g) (x : Fin n → ℝ) :
    (subgradientInequalitySet (fun y => (g y : EReal)) x).Nonempty := by
  obtain ⟨p, hp⟩ := subdifferentialAt_nonempty_of_convexOn hg x
  exact ⟨p.toLinearMap, (mem_subdifferential_iff_mem_inequalitySet.mp
    (mem_strongDualSubdifferential.mp hp)).2⟩

/-- A finite Minkowski sum with an empty summand is empty. -/
private theorem sum_eq_empty_of_summand_eq_empty
    {α : Type*} [AddCommMonoid α] {m : ℕ} (S : Fin m → Set α) (i : Fin m) (hi : S i = ∅) :
    (∑ j, S j) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨parts, hparts, _⟩ := (Set.mem_fintype_sum _ _).mp hp
  simpa [hi] using hparts i

/-- If the zero sublevel sets of finitely many real convex constraints share an intrinsic-interior
point, the algebraic subdifferential of the indicator reformulation is the objective
subdifferential plus the Minkowski sum of the indicator subdifferentials. -/
theorem subgradientInequalitySet_eq_sum
    {n m : ℕ} (f₀ : (Fin n → ℝ) → ℝ) (constraints : Fin m → (Fin n → ℝ) → ℝ)
    (hf₀ : ConvexOn ℝ (Set.univ : Set (Fin n → ℝ)) f₀)
    (hconstraints : ∀ i : Fin m, ConvexOn ℝ (Set.univ : Set (Fin n → ℝ)) (constraints i))
    (hri :
      ∃ z : Fin n → ℝ,
        ∀ i : Fin m, z ∈ intrinsicInterior ℝ {y : Fin n → ℝ | constraints i y ≤ 0})
    (x : Fin n → ℝ) :
    subgradientInequalitySet (indicatorReformulationObjective f₀ constraints) x =
      (subgradientInequalitySet (fun y : Fin n → ℝ => ((f₀ y : ℝ) : EReal)) x :
          Set (Module.Dual ℝ (Fin n → ℝ))) +
        ∑ i : Fin m,
          (subgradientInequalitySet (extendedIndicator {y : Fin n → ℝ | constraints i y ≤ 0}) x :
            Set (Module.Dual ℝ (Fin n → ℝ))) := by
  classical
  let C : Fin m → Set (Fin n → ℝ) := fun i => {y | constraints i y ≤ 0}
  let F : Fin (m + 1) → (Fin n → ℝ) → EReal :=
    Fin.cases (fun y => (f₀ y : EReal)) (fun i => extendedIndicator (C i))
  have hObj : (fun y => ∑ j, F j y) = indicatorReformulationObjective f₀ constraints := by
    funext y
    rw [Fin.sum_univ_succ]
    simp only [F, Fin.cases_zero, Fin.cases_succ, indicatorReformulationObjective]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : y ∈ C i
    · rw [extendedIndicator_of_mem hi, ite_eq_left hi]
    · rw [extendedIndicator_of_not_mem hi, ite_eq_right hi]
  have hdom :
      effective_domain (fun y => (f₀ y : EReal)) = Set.univ := by
    ext y
    simp [mem_effective_domain]
  have hneBot : ∀ j y, F j y ≠ ⊥ := by
    intro j
    refine Fin.cases (by simp [F]) (fun i y => ?_) j
    change extendedIndicator (C i) y ≠ ⊥
    by_cases hy : y ∈ C i <;> simp [hy]
  have hconv : ∀ j, is_convex_function (F j) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · change is_convex_function (fun y => (f₀ y : EReal))
      apply (is_convex_function_iff_convexOn_toReal (fun y _ => EReal.coe_ne_bot (f₀ y))).mpr
      simpa [hdom] using hf₀
    · change is_convex_function (extendedIndicator (C i))
      exact extendedIndicator_isConvexFunction_of_convex _ (by
        simpa [C] using (hconstraints i).convex_le 0)
  obtain ⟨z, hz⟩ := hri
  have hzri : ∀ j, z ∈ intrinsicInterior ℝ (effective_domain (F j)) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [F, hdom]
    · simpa [F, C] using hz i
  have hzdom (j) : z ∈ effective_domain (F j) :=
    intrinsicInterior_subset (hzri j)
  have hsumDom : (effective_domain (fun y => ∑ j, F j y)).Nonempty := by
    refine ⟨z, mem_effective_domain.mpr ?_⟩
    exact ereal_sum_lt_top _ _ (fun j _ => mem_effective_domain.mp (hzdom j))
  have hcompare (j) : subgradientInequalitySet (F j) x = subdifferential (F j) x :=
    subgradientInequalitySet_eq_subdifferential_of_nonempty_domain ⟨z, hzdom j⟩ x
  have hsum := Subdifferential.sum_eq_of_intrinsicInterior F x hneBot hconv
    ⟨z, Set.mem_iInter.mpr hzri⟩
  rw [← hObj, subgradientInequalitySet_eq_subdifferential_of_nonempty_domain hsumDom, hsum]
  simp only [← hcompare, Fin.sum_univ_succ, F, Fin.cases_zero, Fin.cases_succ, C]

private theorem indicator_sublevel_mem_iff
    {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {z x : Fin n → ℝ} (hz : g z < 0) (hx : g x ≤ 0) (p : Module.Dual ℝ (Fin n → ℝ)) :
    p ∈ subgradientInequalitySet (extendedIndicator {y | g y ≤ 0}) x ↔
      ∃ t : ℝ, 0 ≤ t ∧ t * g x = 0 ∧
        p ∈ t • subgradientInequalitySet (fun y => (g y : EReal)) x := by
  classical
  let C : Set (Fin n → ℝ) := {y | g y ≤ 0}
  have hxC : x ∈ C := hx
  rw [subgradientInequalitySet_eq_subdifferential (mem_effective_domain_extendedIndicator.mpr hxC),
    subdifferential_extended_indicator_eq_normal_cone, mem_normal_cone C hxC]
  constructor
  · intro hp
    by_cases hs : g x < 0
    · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
        (mem_interior_iff_mem_nhds.mp (mem_interior_sublevel_of_lt hg hs))
      have hdir (v : Fin n → ℝ) : p v ≤ 0 := by
        let t := ε / (‖v‖ + 1)
        have ht : 0 < t := div_pos hε (by positivity)
        have hd : t * ‖v‖ < ε := by
          dsimp [t]
          rw [div_mul_eq_mul_div]
          apply (div_lt_iff₀ (show 0 < ‖v‖ + 1 by positivity)).2
          linarith
        have hmem : x + t • v ∈ Metric.ball x ε := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ht] using hd
        have hle := hp (x + t • v) (hball hmem)
        have hmul : t * p v ≤ 0 := by
          simpa [smul_eq_mul] using hle
        exact nonpos_of_mul_nonpos_right hmul ht
      have hp0 : p = 0 := by
        apply LinearMap.ext
        intro v
        have hneg := hdir (-v)
        simp only [map_neg, neg_nonpos] at hneg
        change p v = 0
        exact le_antisymm (hdir v) hneg
      obtain ⟨q, hq⟩ := coe_subgradientInequalitySet_nonempty hg x
      exact ⟨0, le_rfl, zero_mul _, Set.mem_smul_set.mpr ⟨q, hq, by simp [hp0]⟩⟩
    · let f : (Fin n → ℝ) →ₗ[ℝ] ℝ := -p
      let G : Fin 1 → (Fin n → ℝ) → ℝ := fun _ => g
      have hmin : IsMinOn (fun y => f y) (inequality_feasible_set G) x := by
        rw [isMinOn_iff]
        intro y hy
        have hle := hp y (hy 0)
        simpa [f, map_sub] using hle
      obtain ⟨u, hu⟩ :=
        ReasLib.Optimization.Optimality.exists_kkt_multiplier_of_isMinOn_of_slaters_condition
          (fun y => f y) G x (f.convexOn convex_univ) (fun _ => hg) (fun _ => hx)
          hmin ⟨z, fun _ => hz⟩
      have hstat := hu.stationarity
      rw [Fin.sum_univ_one, Set.mem_add] at hstat
      obtain ⟨a, ha, b, hb, hab⟩ := hstat
      obtain ⟨q, hq, hqb⟩ := Set.mem_smul_set.mp hb
      have ha_eq : a.toLinearMap = f := by
        apply LinearMap.ext
        intro v
        have hpv := (mem_subdifferentialAt_iff (fun y => f y) x a).mp ha (x + v)
        have hnv := (mem_subdifferentialAt_iff (fun y => f y) x a).mp ha (x + -v)
        simp only [add_sub_cancel_left, map_add, map_neg] at hpv hnv
        change a v = f v
        linarith
      have hb_eq : b.toLinearMap = p := by
        apply LinearMap.ext
        intro v
        have h := congrArg (fun w : StrongDual ℝ (Fin n → ℝ) => w v) hab
        have ha' : a v = -(p v) := DFunLike.congr_fun ha_eq v
        change a v + b v = 0 at h
        change b v = p v
        linarith
      refine ⟨u 0, hu.nonneg 0, hu.complementary_slackness 0,
        Set.mem_smul_set.mpr ⟨q.toLinearMap, ?_, ?_⟩⟩
      · exact (mem_subdifferential_iff_mem_inequalitySet.mp
          (mem_strongDualSubdifferential.mp hq)).2
      · rw [← hb_eq, ← hqb]
        rfl
  · rintro ⟨t, ht, htx, hpt⟩ y hy
    obtain ⟨q, hq, rfl⟩ := Set.mem_smul_set.mp hpt
    have hineq := (mem_subgradientInequalitySet.mp hq) y
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
    have hy' : g y ≤ 0 := hy
    have hmul := mul_le_mul_of_nonneg_left hineq ht
    change t * q (y - x) ≤ 0
    rw [mul_add, htx, zero_add] at hmul
    exact hmul.trans (mul_nonpos_of_nonneg_of_nonpos ht hy')

/-- Let
`f(x) = f₀(x) + ∑ i, δ(x | Cᵢ)` with `Cᵢ = {y | constraints i y ≤ 0}`, where `f₀` and all
`constraints i` are convex on `ℝ^n`. Assume there exists a point `x°` such that
`constraints i x° < 0` for every `i`. Then for every `x`, (1) `∂f(x)` is nonempty if and only if
`x` is feasible, meaning `constraints i x ≤ 0` for all `i`; and (2) whenever `x` is feasible,
`∂f(x)` is the union over all multiplier vectors `lambda` with `lambda i ≥ 0` and
`lambda i * constraints i x = 0` of the Minkowski sums
`∂f₀(x) + lambda 1 ∂constraints 1(x) + ··· + lambda m ∂constraints m(x)`. -/
theorem subgradientInequalitySet_slater
    {n m : ℕ} (f₀ : (Fin n → ℝ) → ℝ) (constraints : Fin m → (Fin n → ℝ) → ℝ)
    (hf₀ : ConvexOn ℝ Set.univ f₀)
    (hconstraints : ∀ i : Fin m, ConvexOn ℝ Set.univ (constraints i))
    (hslater : ∃ xCirc : Fin n → ℝ, ∀ i : Fin m, constraints i xCirc < 0)
    (x : Fin n → ℝ) :
    (subgradientInequalitySet (indicatorReformulationObjective f₀ constraints) x ≠ ∅ ↔
      ∀ i : Fin m, constraints i x ≤ 0) ∧
      ((∀ i : Fin m, constraints i x ≤ 0) →
        subgradientInequalitySet (indicatorReformulationObjective f₀ constraints) x =
          Set.iUnion fun lambda :
            {lambda : Fin m → ℝ // ∀ i : Fin m, 0 ≤ lambda i ∧ lambda i * constraints i x = 0} =>
              (subgradientInequalitySet (fun y : Fin n → ℝ => ((f₀ y : ℝ) : EReal)) x :
                  Set (Module.Dual ℝ (Fin n → ℝ))) +
                ∑ i : Fin m,
                  (lambda.1 i) •
                    (subgradientInequalitySet
                      (fun y : Fin n → ℝ => ((constraints i y : ℝ) : EReal)) x :
                        Set (Module.Dual ℝ (Fin n → ℝ)))) := by
  classical
  obtain ⟨z, hz⟩ := hslater
  let C : Fin m → Set (Fin n → ℝ) := fun i => {y | constraints i y ≤ 0}
  let S : Fin m → Set (Module.Dual ℝ (Fin n → ℝ)) :=
    fun i => subgradientInequalitySet (extendedIndicator (C i)) x
  let A := subgradientInequalitySet (fun y => (f₀ y : EReal)) x
  have hsplit : subgradientInequalitySet (indicatorReformulationObjective f₀ constraints) x =
      A + ∑ i, S i :=
    subgradientInequalitySet_eq_sum f₀ constraints hf₀ hconstraints
      ⟨z, fun i => mem_intrinsicInterior_sublevel_of_lt (hconstraints i) (hz i)⟩ x
  have hcases (hx : ∀ i, constraints i x ≤ 0) (i) (p) :
      p ∈ S i ↔ ∃ t : ℝ, 0 ≤ t ∧ t * constraints i x = 0 ∧
        p ∈ t • subgradientInequalitySet (fun y => (constraints i y : EReal)) x :=
    indicator_sublevel_mem_iff (hconstraints i) (hz i) (hx i) p
  rw [hsplit]
  constructor
  · constructor
    · intro hn i
      by_contra hi
      have hdom : (effective_domain (extendedIndicator (C i))).Nonempty :=
        ⟨z, mem_effective_domain_extendedIndicator.mpr (le_of_lt (hz i))⟩
      have hempty : S i = ∅ := by
        dsimp [S]
        rw [subgradientInequalitySet_eq_subdifferential_of_nonempty_domain hdom,
          subdifferential_extended_indicator_eq_normal_cone]
        exact normal_cone_eq_empty_of_not_mem _ hi
      exact hn (by simp [sum_eq_empty_of_summand_eq_empty S i hempty])
    · intro hx
      obtain ⟨a, ha⟩ := coe_subgradientInequalitySet_nonempty hf₀ x
      have hzero (i) : (0 : Module.Dual ℝ (Fin n → ℝ)) ∈ S i := by
        obtain ⟨q, hq⟩ := coe_subgradientInequalitySet_nonempty (hconstraints i) x
        exact (hcases hx i 0).mpr
          ⟨0, le_rfl, zero_mul _, Set.mem_smul_set.mpr ⟨q, hq, zero_smul _ _⟩⟩
      have hsum : (0 : Module.Dual ℝ (Fin n → ℝ)) ∈ ∑ i, S i :=
        (Set.mem_fintype_sum _ _).mpr ⟨fun _ => 0, hzero, by simp⟩
      exact Set.nonempty_iff_ne_empty.mp ⟨a + 0, Set.mem_add.mpr ⟨a, ha, 0, hsum, rfl⟩⟩
  · intro hx
    ext p
    constructor
    · rintro hp
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hp
      obtain ⟨q, hq, rfl⟩ := (Set.mem_fintype_sum _ _).mp hb
      choose u hu hux huq using fun i => (hcases hx i (q i)).mp (hq i)
      exact Set.mem_iUnion.mpr ⟨⟨u, fun i => ⟨hu i, hux i⟩⟩,
        Set.mem_add.mpr ⟨a, ha, ∑ i, q i, (Set.mem_fintype_sum _ _).mpr ⟨q, huq, rfl⟩, rfl⟩⟩
    · intro hp
      obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hp
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hu
      obtain ⟨q, hq, rfl⟩ := (Set.mem_fintype_sum _ _).mp hb
      exact Set.mem_add.mpr ⟨a, ha, ∑ i, q i, (Set.mem_fintype_sum _ _).mpr
        ⟨q, fun i => (hcases hx i (q i)).mpr ⟨u.1 i, (u.2 i).1, (u.2 i).2, hq i⟩, rfl⟩, rfl⟩

end IndicatorReformulation
