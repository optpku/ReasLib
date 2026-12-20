/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.EReal.Operations

/-!
# Interiors of finite domains

A convex extended-real-valued function with an interior point where its value is
finite is proper. In particular, it never takes the value negative infinity.
A finite family of convex functions with a common interior point of their finite
domains has a convex sum with the same point in the interior of its finite domain.

Interior membership also pulls back along affine maps with finite-dimensional
source. The two-term finite-domain inclusion holds for arbitrary extended-real
functions on a topological space.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 3.
-/

@[expose] public section

universe u v

open Filter
open scoped Topology

section

variable {V : Type u} {E : Type v}
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Interior finite-domain membership pulls back along an affine map with finite-dimensional
domain. -/
lemma mem_interior_finiteDomain_precompose_affineMap
    (f : E → EReal) (φ : V →ᵃ[ℝ] E) (x : V)
    (hφx : φ x ∈ interior (finite_domain f)) :
    x ∈ interior (finite_domain (fun y ↦ f (φ y))) := by
  -- Pull the open interior neighborhood back through the continuous affine map.
  have hpre : x ∈ φ ⁻¹' interior (finite_domain f) := hφx
  have hpull :
      x ∈ interior (φ ⁻¹' finite_domain f) :=
    preimage_interior_subset_interior_preimage
      (AffineMap.continuous_of_finiteDimensional φ) hpre
  simpa [finite_domain_precompose_affineMap_eq_preimage] using hpull

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex extended-real-valued function with an interior point of its finite domain never
takes the value `⊥`. -/
lemma valueNeBotOfMemInteriorFiniteDomain
    (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) :
    ∀ y : E, f y ≠ ⊥ := by
  intro y
  have hxfd : x ∈ finite_domain f := interior_subset hx
  by_contra hy_bot
  by_cases hxy : y = x
  · exact hxfd.2 (hxy ▸ hy_bot)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
  let t : ℝ := min 1 (ε / (‖y - x‖ + 1))
  have ht_pos : 0 < t := by
    -- Choose a short step so the translated point stays inside the interior ball around `x`.
    dsimp [t]
    refine lt_min zero_lt_one ?_
    positivity
  have ht_nonneg : 0 ≤ t := ht_pos.le
  have hnorm_lt : ‖(-t) • (y - x)‖ < ε := by
    have hle : t ≤ ε / (‖y - x‖ + 1) := by
      dsimp [t]
      exact min_le_right _ _
    have hden : 0 < ‖y - x‖ + 1 := by positivity
    have hscaled : t * (‖y - x‖ + 1) ≤ ε := by
      have hmul := mul_le_mul_of_nonneg_right hle hden.le
      calc
        t * (‖y - x‖ + 1) ≤ (ε / (‖y - x‖ + 1)) * (‖y - x‖ + 1) := hmul
        _ = ε := by field_simp [hden.ne']
    have hlt_aux : t * ‖y - x‖ < t * (‖y - x‖ + 1) := by
      nlinarith [ht_pos]
    have htv : t * ‖y - x‖ < ε := lt_of_lt_of_le hlt_aux hscaled
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg] using htv
  let z : E := x + (-t) • (y - x)
  have hz_mem : z ∈ finite_domain f := by
    have hz_ball : z ∈ Metric.ball x ε := by
      -- The translated point is chosen inside the interior ball around `x`.
      simpa [z, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hnorm_lt
    exact interior_subset (hball hz_ball)
  let θ : ℝ := t / (1 + t)
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    -- The convex-combination weight belongs to `(0, 1)`.
    dsimp [θ]
    constructor
    · positivity
    · have ht1 : 0 < 1 + t := by positivity
      have htt : t < 1 + t := by linarith
      exact (div_lt_one ht1).2 htt
  have hz_epi : f z ≤ ((f z).toReal : EReal) := by
    exact EReal.le_coe_toReal (ne_of_lt (mem_effective_domain.mp hz_mem.1))
  have hx_combo : x = θ • y + (1 - θ) • z := by
    -- Rewrite `x` as a strict convex combination of `y` and the nearby finite point `z`.
    have hx_combo' :
        x = (t / (1 + t)) • y + (1 - t / (1 + t)) • (x + (-t) • (y - x)) := by
      have ht1 : (1 + t) ≠ 0 := by positivity
      rw [Convex.combo_eq_smul_sub_add (by ring : t / (1 + t) + (1 - t / (1 + t)) = 1)]
      have hθ' : 1 - t / (1 + t) = 1 / (1 + t) := by
        field_simp [ht1]
        ring
      rw [hθ']
      have hz_sub : (x + (-t) • (y - x)) - y = (1 + t) • (x - y) := by
        calc
          (x + (-t) • (y - x)) - y = x + t • x - (y + t • y) := by
            simp [sub_eq_add_neg]
            abel
          _ = (1 + t) • (x - y) := by
            rw [smul_sub, add_smul, add_smul]
            simp [sub_eq_add_neg, add_comm, add_assoc]
      rw [hz_sub, smul_smul]
      field_simp [ht1]
      simp
    simpa [θ, z] using hx_combo'
  have hepigraph :
      Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
    (is_convex_function_iff_convex_real_epigraph f).mp hconvex
  have hbelow (R : ℝ) : f x ≤ (R : EReal) := by
    -- Push an arbitrary real height down from `y = ⊥` to `x` through the epigraph convexity.
    let ry : ℝ := (R - (1 - θ) * (f z).toReal) / θ
    have hy_epi : ((y, ry) : E × ℝ) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
      simp [ry, hy_bot]
    have hz_epi' : ((z, (f z).toReal) : E × ℝ) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
      simpa using hz_epi
    have hcombo_mem :
        θ • ((y, ry) : E × ℝ) + (1 - θ) • ((z, (f z).toReal) : E × ℝ) ∈
          {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
      hepigraph hy_epi hz_epi' hθ.1.le (sub_nonneg.mpr hθ.2.le) (by ring)
    have hpair :
        ((x, R) : E × ℝ) =
          θ • ((y, ry) : E × ℝ) + (1 - θ) • ((z, (f z).toReal) : E × ℝ) := by
      ext
      · simpa [ry] using hx_combo
      · dsimp [ry]
        field_simp [hθ.1.ne']
        ring_nf
    have hxR_mem : ((x, R) : E × ℝ) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
      rw [hpair]
      exact hcombo_mem
    exact hxR_mem
  have hbot : f x = ⊥ := by
    -- Since every real height lies above `f x`, the only possibility is `f x = ⊥`.
    rw [EReal.eq_bot_iff_forall_lt]
    intro R
    have hltR : (R - 1 : ℝ) < R := by linarith
    exact lt_of_le_of_lt (hbelow (R - 1)) (by exact_mod_cast hltR)
  exact hxfd.2 hbot


variable (f : E → EReal) (x : E)

/-- A convex extended-real-valued function with an interior point of its finite domain is proper. -/
theorem properExtendedRealFunctionOfConvexInteriorFiniteDomain
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    IsProperExtendedRealFunction f := by
  refine ⟨valueNeBotOfMemInteriorFiniteDomain (f := f) (x := x) hconvex hx, ?_⟩
  -- The interior finite-domain hypothesis already supplies a finite effective-domain point.
  exact ⟨x, (interior_subset hx).1⟩

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common interior point of the finite domains of two convex extended-real-valued functions
is an interior point of the finite domain of their sum. -/
lemma memInterior_finiteDomain_add_of_memInteriors
    {f₁ f₂ : E → EReal} {x : E}
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂)) :
    x ∈ interior (finite_domain (f₁ + f₂)) := by
  have hne₁ : ∀ y, f₁ y ≠ ⊥ :=
    valueNeBotOfMemInteriorFiniteDomain f₁ x hconvex₁ hx₁
  have hne₂ : ∀ y, f₂ y ≠ ⊥ :=
    valueNeBotOfMemInteriorFiniteDomain f₂ x hconvex₂ hx₂
  have hsum_ne_bot : ∀ y, (f₁ + f₂) y ≠ ⊥ := by
    intro y
    simpa [Pi.add_apply] using EReal.add_ne_bot_iff.mpr ⟨hne₁ y, hne₂ y⟩
  have hsubset :
      finite_domain f₁ ∩ finite_domain f₂ ⊆ finite_domain (f₁ + f₂) := by
    intro y hy
    rcases hy with ⟨hy₁, hy₂⟩
    rcases hy₁ with ⟨hy₁_eff, hy₁_ne_bot⟩
    rcases hy₂ with ⟨hy₂_eff, hy₂_ne_bot⟩
    refine ⟨?_, hsum_ne_bot y⟩
    exact mem_effective_domain.mpr <| by
      simpa [Pi.add_apply] using
        EReal.add_lt_top (mem_effective_domain.mp hy₁_eff).ne (mem_effective_domain.mp hy₂_eff).ne
  -- First intersect the two interior neighborhoods, then push them into the sum finite domain.
  have hx_inter : x ∈ interior (finite_domain f₁ ∩ finite_domain f₂) := by
    simpa [interior_inter] using Set.mem_inter hx₁ hx₂
  exact interior_mono hsubset hx_inter

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type u}

/-- A finite pointwise sum of convex extended-real-valued functions is convex if their finite
domains have a common interior point. -/
theorem is_convex_function_finset_sumOn
    (f : ι → E → EReal) (x : E) (s : Finset ι)
    (hconvex : ∀ i ∈ s, is_convex_function (f i))
    (hx : ∀ i ∈ s, x ∈ interior (finite_domain (f i))) :
    is_convex_function (fun y ↦ s.sum (fun i ↦ f i y)) := by
  have hne_bot : ∀ i ∈ s, ∀ y, f i y ≠ ⊥ := by
    intro i hi y
    have hproper : IsProperExtendedRealFunction (f i) :=
      properExtendedRealFunctionOfConvexInteriorFiniteDomain
        (f := f i) (x := x) (hconvex i hi) (hx i hi)
    exact hproper.ne_bot y
  -- Reuse the Chapter 2 weighted-sum convexity theorem with unit weights.
  simpa using
    is_convex_function_finset_nonneg_weighted_sum s hconvex hne_bot (fun _ ↦ 1)

/-- A common interior point of the finite domains of convex extended-real-valued functions
is an interior point of the finite domain of every finite partial sum. -/
theorem memInterior_finiteDomain_finset_sumOn
    (f : ι → E → EReal) (x : E) (s : Finset ι)
    (hconvex : ∀ i ∈ s, is_convex_function (f i))
    (hx : ∀ i ∈ s, x ∈ interior (finite_domain (f i))) :
    x ∈ interior (finite_domain (fun y ↦ s.sum (fun i ↦ f i y))) := by
  classical
  revert hconvex hx
  refine Finset.induction_on s ?_ ?_
  · intro hconvex hx
    simp [finite_domain, effective_domain]
  · intro i s hi ih hconvex hx
    have hconvex_i : is_convex_function (f i) := hconvex i (Finset.mem_insert_self i s)
    have hx_i : x ∈ interior (finite_domain (f i)) := hx i (Finset.mem_insert_self i s)
    have hconvex_s : ∀ j ∈ s, is_convex_function (f j) := by
      intro j hj
      exact hconvex j (Finset.mem_insert_of_mem hj)
    have hx_s : ∀ j ∈ s, x ∈ interior (finite_domain (f j)) := by
      intro j hj
      exact hx j (Finset.mem_insert_of_mem hj)
    have htailConvex :
        is_convex_function (fun y ↦ s.sum (fun j ↦ f j y)) :=
      is_convex_function_finset_sumOn f x s hconvex_s hx_s
    have htailInterior :
        x ∈ interior (finite_domain (fun y ↦ s.sum (fun j ↦ f j y))) :=
      ih hconvex_s hx_s
    -- Reduce the insert case to the established two-function interior lemma.
    simpa [Finset.sum_insert, hi, Pi.add_apply] using!
      memInterior_finiteDomain_add_of_memInteriors hconvex_i htailConvex hx_i htailInterior

end

/-- A point in the interiors of the finite domains of both summands lies in the interior of the
finite domain of their pointwise sum. -/
lemma mem_interior_finite_domain_add_of_mem_interiors
    {E : Type*} [TopologicalSpace E]
    (f₁ f₂ : E → EReal) {x : E}
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂)) :
    x ∈ interior (finite_domain (f₁ + f₂)) := by
  -- First place `x` in the interior of the intersection of the two finite domains.
  have hx_inter : x ∈ interior (finite_domain f₁ ∩ finite_domain f₂) := by
    rw [interior_inter]
    exact ⟨hx₁, hx₂⟩
  -- Then show that any point where both summands are finite is also a finite point of the sum.
  have hsubset : finite_domain f₁ ∩ finite_domain f₂ ⊆ finite_domain (f₁ + f₂) := by
    intro y hy
    rcases hy with ⟨hy₁, hy₂⟩
    rcases hy₁ with ⟨hy₁_top, hy₁_bot⟩
    rcases hy₂ with ⟨hy₂_top, hy₂_bot⟩
    refine ⟨?_, ?_⟩
    · exact EReal.add_lt_top (ne_of_lt hy₁_top) (ne_of_lt hy₂_top)
    · exact (EReal.add_ne_bot_iff).2 ⟨hy₁_bot, hy₂_bot⟩
  -- Monotonicity of interior finishes the propagation step for the sum rule.
  exact interior_mono hsubset hx_inter

end
