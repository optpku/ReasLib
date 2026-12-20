/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.EReal
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.NormalCone

/-!
# Fréchet and limiting normal cones

The Fréchet, strong limiting, and weak-star limiting normal cones of a set
are the corresponding subdifferentials of its extended-real indicator.
For a point of the set, a Fréchet normal is a continuous linear functional
whose value on nearby feasible displacements is bounded above by any
positive multiple of the displacement norm, locally. For convex sets this
recovers the convex normal cone, and in finite dimensions the two limiting
normal cones agree.

A differentiable function at a constrained local minimum has its negative
derivative in the Fréchet normal cone. The module also expresses limiting
stationarity for the sum of a differentiable objective and an indicator.
-/

@[expose] public section

section
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Local Fréchet normals, defined for arbitrary sets through the extended indicator.
Convexity and closedness are not required. -/
noncomputable def frechetNormalCone (C : Set E) (x : E) : Set (StrongDual ℝ E) :=
  frechetSubdifferential (extendedIndicator C) x

theorem mem_frechetNormalCone_iff {C : Set E} {x : E} {p : StrongDual ℝ E} :
    p ∈ frechetNormalCone C x ↔ x ∈ C ∧
      ∀ ε > 0, ∀ᶠ y in 𝓝 x, y ∈ C → p (y-x) ≤ ε*‖y-x‖ := by
  constructor
  · rintro ⟨r,hr,hp⟩
    have hx : x ∈ C := by
      by_contra hn
      simp [extendedIndicator_of_not_mem hn] at hr
    have hr0 : r = 0 := by simpa [extendedIndicator_of_mem hx] using hr.symm
    subst r
    refine ⟨hx,fun ε hε => ?_⟩
    filter_upwards [hp ε hε] with y hy hyC
    rw [extendedIndicator_of_mem hyC] at hy
    have hh : 0+p (y-x)-ε*‖y-x‖ ≤ 0 := EReal.coe_le_coe_iff.mp hy
    linarith
  · rintro ⟨hx,hp⟩
    refine ⟨0,by simpa using extendedIndicator_of_mem hx,fun ε hε => ?_⟩
    filter_upwards [hp ε hε] with y hy
    by_cases hyC : y ∈ C
    · rw [extendedIndicator_of_mem hyC]
      exact EReal.coe_le_coe_iff.mpr (by have := hy hyC; linarith)
    · rw [extendedIndicator_of_not_mem hyC]
      exact le_top

theorem frechetNormalCone_eq_empty_of_not_mem {C : Set E} {x : E} (hx : x ∉ C) :
    frechetNormalCone C x = ∅ := by
  ext p
  simp [mem_frechetNormalCone_iff,hx]

theorem zero_mem_frechetNormalCone_iff {C : Set E} {x : E} :
    (0 : StrongDual ℝ E) ∈ frechetNormalCone C x ↔ x ∈ C := by
  rw [mem_frechetNormalCone_iff]
  simp only [zero_apply]
  exact ⟨fun h => h.1,fun hx => ⟨hx,fun ε hε => Filter.Eventually.of_forall
    (fun y _ => mul_nonneg hε.le (norm_nonneg _))⟩⟩

/- Global support normals are local Fréchet normals, for any set. -/
theorem mem_frechetNormalCone_of_mem_normal_cone {C : Set E} {x : E}
    {p : StrongDual ℝ E} (hp : p.toLinearMap ∈ normal_cone C x) :
    p ∈ frechetNormalCone C x := by
  have hx : x ∈ C := hp.1
  rw [mem_frechetNormalCone_iff]
  refine ⟨hx,fun ε hε => Filter.Eventually.of_forall (fun y hy => ?_)⟩
  exact ((mem_normal_cone C hx p.toLinearMap).mp hp y hy).trans
    (mul_nonneg hε.le (norm_nonneg _))

/- For convex sets, local Fréchet normals coincide with continuous global support
normals. Algebraic duals are restricted by the continuous-dual inclusion. -/
theorem mem_frechetNormalCone_iff_mem_normal_cone {C : Set E} (hC : Convex ℝ C)
    {x : E} {p : StrongDual ℝ E} :
    p ∈ frechetNormalCone C x ↔ p.toLinearMap ∈ normal_cone C x := by
  refine ⟨?_,mem_frechetNormalCone_of_mem_normal_cone⟩
  intro hp
  obtain ⟨hx,hp⟩ := mem_frechetNormalCone_iff.mp hp
  apply (mem_normal_cone C hx p.toLinearMap).mpr
  intro y hy
  by_contra hn
  have hpd : 0 < p (y-x) := lt_of_not_ge hn
  have hnorm : 0 < ‖y-x‖ := by
    apply norm_pos_iff.mpr
    intro he
    simp [he] at hpd
  let ε := p (y-x)/(2*‖y-x‖)
  have hε : 0 < ε := div_pos hpd (by positivity)
  let a : ℕ → ℝ := fun n => 1/(n+1)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : Tendsto (fun n => x+a n • (y-x)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (ha.smul_const (y-x))
  have hev : ∀ᶠ n : ℕ in atTop, x+a n • (y-x) ∈ C →
      p ((x+a n • (y-x))-x) ≤ ε*‖(x+a n • (y-x))-x‖ := hu.eventually (hp ε hε)
  obtain ⟨n,hn⟩ := hev.exists
  have han : 0 < a n := by dsimp [a]; positivity
  have ha1 : a n ≤ 1 := by dsimp [a]; apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz := hn (hC.add_smul_sub_mem hx hy ⟨han.le,ha1⟩)
  rw [add_sub_cancel_left,map_smul,smul_eq_mul,norm_smul,
    Real.norm_of_nonneg han.le] at hz
  have hh : p (y-x) ≤ ε*‖y-x‖ := by nlinarith
  have he : ε*‖y-x‖ = p (y-x)/2 := by dsimp [ε]; field_simp
  rw [he] at hh
  linarith

/- Norm-sequential limiting normals of an arbitrary set. -/
noncomputable def strongLimitingNormalCone (C : Set E) (x : E) : Set (StrongDual ℝ E) :=
  strongLimitingSubdifferential (extendedIndicator C) x

/- Weak-star-sequential limiting normals; no arbitrary closure is implicit. -/
noncomputable def weakStarLimitingNormalCone (C : Set E) (x : E) : Set (StrongDual ℝ E) :=
  weakStarLimitingSubdifferential (extendedIndicator C) x

theorem frechetNormalCone_subset_strongLimitingNormalCone (C : Set E) (x : E) :
    Set.Subset (frechetNormalCone C x) (strongLimitingNormalCone C x) :=
  frechetSubdifferential_subset_strongLimitingSubdifferential _ _

theorem strongLimitingNormalCone_subset_weakStarLimitingNormalCone (C : Set E) (x : E) :
    Set.Subset (strongLimitingNormalCone C x) (weakStarLimitingNormalCone C x) :=
  strongLimitingSubdifferential_subset_weakStarLimitingSubdifferential _ _

theorem strongLimitingNormalCone_eq_empty_of_not_mem {C : Set E} {x : E} (hx : x ∉ C) :
    strongLimitingNormalCone C x = ∅ :=
  strongLimitingSubdifferential_eq_empty_of_eq_top (extendedIndicator_of_not_mem hx)

theorem weakStarLimitingNormalCone_eq_empty_of_not_mem {C : Set E} {x : E} (hx : x ∉ C) :
    weakStarLimitingNormalCone C x = ∅ :=
  weakStarLimitingSubdifferential_eq_empty_of_eq_top (extendedIndicator_of_not_mem hx)

theorem strongLimitingNormalCone_eq_weakStarLimitingNormalCone_of_finiteDimensional
    [FiniteDimensional ℝ E] (C : Set E) (x : E) :
    strongLimitingNormalCone C x = weakStarLimitingNormalCone C x :=
  strongLimitingSubdifferential_eq_weakStarLimitingSubdifferential_of_finiteDimensional _ _

/- A differentiable local constrained minimum has the negative derivative as a
Fréchet normal, without convexity, closedness or completeness assumptions. -/
theorem IsLocalMinOn.neg_mem_frechetNormalCone {f : E → ℝ} {C : Set E} {x : E}
    {p : StrongDual ℝ E} (hmin : IsLocalMinOn f C x) (hx : x ∈ C)
    (hf : HasFDerivAt f p x) : -p ∈ frechetNormalCone C x := by
  have hlocal : IsLocalMin (fun y => extendedIndicator C y+(f y : EReal)) x := by
    have hm : ∀ᶠ y in 𝓝 x, y ∈ C → f x ≤ f y := eventually_nhdsWithin_iff.mp hmin
    filter_upwards [hm] with y hy
    rw [extendedIndicator_of_mem hx,zero_add]
    by_cases hyC : y ∈ C
    · rw [extendedIndicator_of_mem hyC,zero_add]
      exact EReal.coe_le_coe_iff.mpr (hy hyC)
    · rw [extendedIndicator_of_not_mem hyC,EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hz := hlocal.zero_mem_frechetSubdifferential
    ⟨f x,by rw [extendedIndicator_of_mem hx,zero_add]⟩
  have h := hf.mem_frechetSubdifferential_add_real_iff.mp hz
  simpa only [zero_sub] using! h

/- Limiting stationarity of a smooth function constrained to an arbitrary set
is exactly membership of its negative derivative in the norm-sequential normal
cone. This is a criticality equivalence, not a sufficient optimality condition. -/
theorem zero_mem_strongLimitingSubdifferential_indicator_add_iff
    {g : E → ℝ} {D : E → StrongDual ℝ E} {C : Set E} {x : E}
    (hg : ∀ᶠ y in 𝓝 x, HasFDerivAt g (D y) y) (hD : ContinuousAt D x) :
    (0 : StrongDual ℝ E) ∈ strongLimitingSubdifferential
      (fun y => extendedIndicator C y+(g y:EReal)) x ↔
      -D x ∈ strongLimitingNormalCone C x := by
  simpa only [zero_sub,strongLimitingNormalCone] using
    (mem_strongLimitingSubdifferential_add_real_iff (F := extendedIndicator C) (p := 0) hg hD)

/- The weak-star-sequential normal counterpart only requires weak-star
continuity of the derivative field, with no convexity or closedness of the set. -/
theorem zero_mem_weakStarLimitingSubdifferential_indicator_add_iff
    {g : E → ℝ} {D : E → StrongDual ℝ E} {C : Set E} {x : E}
    (hg : ∀ᶠ y in 𝓝 x, HasFDerivAt g (D y) y)
    (hD : ContinuousAt (fun y => StrongDual.toWeakDual (D y)) x) :
    (0 : StrongDual ℝ E) ∈ weakStarLimitingSubdifferential
      (fun y => extendedIndicator C y+(g y:EReal)) x ↔
      -D x ∈ weakStarLimitingNormalCone C x := by
  simpa only [zero_sub,weakStarLimitingNormalCone] using
    (mem_weakStarLimitingSubdifferential_add_real_iff (F := extendedIndicator C) (p := 0) hg hD)
