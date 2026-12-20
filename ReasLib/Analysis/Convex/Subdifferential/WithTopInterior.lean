/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.WithTop
public import ReasLib.Analysis.Convex.WithTopDirectionalDerivative
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interior subgradients for functions with positive infinity

At an interior point of the effective domain of a closed convex function, a vector
is a subgradient precisely when its inner pairing is dominated by the right
directional slopes. In particular, the subdifferential of the slope function at
zero equals the subdifferential of the original function at the base point.

In a complete real inner product space, the function is locally bounded above
and its directional slopes are uniformly bounded on the unit ball. The
Hahn–Banach theorem and Riesz representation then give a subgradient.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapter 3.
-/

public section

universe u

open Filter Set
open scoped Pointwise Topology WithTopConvexAnalysis

section

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace WithTopConvexAnalysis

/-- A vector is a subgradient at an interior effective-domain point of a closed convex
function if its inner pairing in every direction is bounded above by the right secant limit. -/
lemma mem_subdifferential_of_le_directionalSlope
    {f : V → WithTop ℝ} (hf : ClosedConvexFunction f) {x : V}
    (hx : x ∈ interior (dom f))
    {d : V → ℝ} {z : V}
    (hsecant :
      ∀ p : V,
        Filter.Tendsto
          (fun α : ℝ ↦
            (withTopRealPart f (x + α • p) - withTopRealPart f x) / α)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (d p)))
    (hpair : ∀ p : V, inner ℝ z p ≤ d p) :
    z ∈ ∂ f(x) := by
  rw [mem_subdifferential_iff]
  refine ⟨interior_subset hx, ?_⟩
  intro y hy
  obtain ⟨_, hdom, _⟩ := exists_directionalSlope_of_mem_interior hf hx
  have hslope := directionalSlope_le_pointDiff hf hx hdom hsecant hy
  have hreal : withTopRealPart f y ≥ withTopRealPart f x + inner ℝ z (y - x) := by
    have hpair' : inner ℝ z (y - x) ≤ d (y - x) := hpair (y - x)
    linarith
  have hxDom : x ∈ dom f := interior_subset hx
  have hcoe :
      (((withTopRealPart f y : ℝ) : WithTop ℝ)) ≥
        (((withTopRealPart f x + inner ℝ z (y - x) : ℝ) : WithTop ℝ)) := by
    exact_mod_cast hreal
  have hfinal :
      f y ≥ (((withTopRealPart f x + inner ℝ z (y - x) : ℝ) : WithTop ℝ)) := by
    rw [← coe_withTopRealPart hy]
    exact hcoe
  calc
    f y ≥ (((withTopRealPart f x + inner ℝ z (y - x) : ℝ) : WithTop ℝ)) := hfinal
    _ = f x + (inner ℝ z (y - x) : WithTop ℝ) := by
          rw [← coe_withTopRealPart hxDom, WithTop.coe_add]

/-- A directional-slope model at an interior point has the same
origin subdifferential as the original function at the base point. -/
lemma subdifferential_directionalSlope_zero_eq
    (f : V → WithTop ℝ) (hf : ClosedConvexFunction f) {x : V}
    (hx : x ∈ interior (dom f))
    {d : V → ℝ}
    (hdom :
      ∀ p : V,
        ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), x + α • p ∈ dom f)
    (hsecant :
      ∀ p : V,
        Filter.Tendsto
          (fun α : ℝ ↦
            (withTopRealPart f (x + α • p) - withTopRealPart f x) / α)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (d p))) :
    ∂ (fun p : V ↦ ((d p : ℝ) : WithTop ℝ))(0) = ∂ f(x) := by
  have hzero : d (0 : V) = 0 :=
    (directionalSlope_isSublinear hf hx hdom hsecant).1
  ext g
  constructor
  · intro hg
    have hpair : ∀ p : V, inner ℝ g p ≤ d p := by
      simpa only [hzero, zero_add, sub_zero] using (mem_subdifferential_coe_real_iff.mp hg)
    exact mem_subdifferential_of_le_directionalSlope hf hx hsecant hpair
  · intro hg
    rcases (mem_subdifferential_iff.mp hg) with ⟨hxDom, hminorant⟩
    apply mem_subdifferential_coe_real_iff.mpr
    simp only [hzero, zero_add, sub_zero]
    intro p
    -- Feed the original subgradient inequality into the secant model and pass to the limit.
    have hconst :
        Filter.Tendsto (fun _ : ℝ ↦ inner ℝ g p)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (inner ℝ g p)) :=
      tendsto_const_nhds
    have hpos :
        ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), 0 < α := by
      simpa using
        (eventually_mem_nhdsWithin :
          ∀ᶠ α : ℝ in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ), α ∈ Set.Ioi (0 : ℝ))
    have hquot_bound :
        ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ),
          inner ℝ g p ≤
            (withTopRealPart f (x + α • p) - withTopRealPart f x) / α := by
      filter_upwards [hdom p, hpos] with α hαDom hαPos
      have hineq :
          f (x + α • p) ≥ f x + (inner ℝ g ((x + α • p) - x) : WithTop ℝ) :=
        hminorant hαDom
      have hreal :
          withTopRealPart f (x + α • p) ≥ withTopRealPart f x + α * inner ℝ g p := by
        rw [← coe_withTopRealPart hαDom, ← coe_withTopRealPart hxDom] at hineq
        have hineqTop :
            (((withTopRealPart f x + α * inner ℝ g p : ℝ) : WithTop ℝ)) ≤
              (((withTopRealPart f (x + α • p) : ℝ) : WithTop ℝ)) := by
          simpa [sub_eq_add_neg, inner_add_right, inner_neg_right, inner_smul_right] using hineq
        exact_mod_cast hineqTop
      have hmul :
          α * inner ℝ g p ≤
            withTopRealPart f (x + α • p) - withTopRealPart f x := by
        linarith
      exact (le_div_iff₀ hαPos).2 (by simpa [mul_comm, sub_eq_add_neg] using hmul)
    have hpair : inner ℝ g p ≤ d p :=
      le_of_tendsto_of_tendsto hconst (hsecant p) hquot_bound
    exact hpair

variable [CompleteSpace V]

/-- A closed convex function is locally bounded above on a ball around
an interior effective-domain point. -/
lemma exists_realPart_upperBound_ball
    {f : V → WithTop ℝ} (hf : ClosedConvexFunction f) {x : V}
    (hx : x ∈ interior (dom f)) :
    ∃ r > 0, Metric.ball x r ⊆ dom f ∧
      ∃ M : ℝ, ∀ y, y ∈ Metric.ball x r → withTopRealPart f y ≤ M := by
  rcases Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.mp hx) with ⟨R, hR, hRsub⟩
  let B : Set V := Metric.ball (0 : V) R
  let C : ℕ → Set V := fun n ↦
    {u : V | f (x + u) ≤ (n : ℝ) ∧ f (x - u) ≤ (n : ℝ)}
  let D : ℕ → Set V := fun n ↦ C n ∪ Bᶜ
  have hclosedC (n : ℕ) : IsClosed (C n) := by
    have hclosed := (hf.isClosed_convex_sublevelSet (n : ℝ)).1
    exact (hclosed.preimage (continuous_const.add continuous_id)).inter
      (hclosed.preimage (continuous_const.sub continuous_id))
  have hclosedD : ∀ n, IsClosed (D n) := by
    intro n
    exact (hclosedC n).union Metric.isOpen_ball.isClosed_compl
  have hcover : ⋃ n, D n = Set.univ := by
    ext u
    constructor
    · intro _
      simp
    · intro _
      by_cases huB : u ∈ B
      · have hxPlusDom : x + u ∈ dom f := by
          exact hRsub (by simpa [B, Metric.mem_ball, dist_eq_norm] using huB)
        have hxMinusDom : x - u ∈ dom f := by
          exact hRsub (by
            simpa [B, Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, add_assoc] using huB)
        obtain ⟨n, hn⟩ := exists_nat_gt
          (max (withTopRealPart f (x + u)) (withTopRealPart f (x - u)))
        have hPlusReal : withTopRealPart f (x + u) ≤ n := by
          exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn)
        have hMinusReal : withTopRealPart f (x - u) ≤ n := by
          exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) hn)
        have hPlusTop : f (x + u) ≤ (n : ℝ) := by
          rw [← coe_withTopRealPart hxPlusDom]
          exact_mod_cast hPlusReal
        have hMinusTop : f (x - u) ≤ (n : ℝ) := by
          rw [← coe_withTopRealPart hxMinusDom]
          exact_mod_cast hMinusReal
        exact Set.mem_iUnion.2 ⟨n, Or.inl ⟨hPlusTop, hMinusTop⟩⟩
      · exact Set.mem_iUnion.2 ⟨0, Or.inr huB⟩
  have hdense : Dense (⋃ n, interior (D n)) :=
    dense_iUnion_interior_of_closed hclosedD hcover
  obtain ⟨u₀, hu₀Dense, hu₀B⟩ :=
    hdense.exists_mem_open Metric.isOpen_ball ⟨0, Metric.mem_ball_self hR⟩
  rcases Set.mem_iUnion.1 hu₀Dense with ⟨n, hu₀IntD⟩
  have hu₀IntC : u₀ ∈ interior (C n) := by
    refine mem_interior_iff_mem_nhds.mpr ?_
    have hDnhds : D n ∈ 𝓝 u₀ := mem_interior_iff_mem_nhds.mp hu₀IntD
    have hBnhds : B ∈ 𝓝 u₀ := Metric.isOpen_ball.mem_nhds hu₀B
    refine Filter.mem_of_superset (Filter.inter_mem hDnhds hBnhds) ?_
    intro v hv
    rcases hv with ⟨hvD, hvB⟩
    rcases hvD with hvC | hvBc
    · exact hvC
    · exact False.elim (hvBc hvB)
  have hsymmC : ∀ n {u : V}, u ∈ C n → -u ∈ C n := by
    intro n u hu
    simpa [C, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hu.symm
  have hconvC (n : ℕ) : Convex ℝ (C n) := by
    have hplus := (hf.isClosed_convex_sublevelSet (n : ℝ)).2.translate_preimage_right x
    have hminus : Convex ℝ {u : V | f (x - u) ≤ (n : ℝ)} := by
      change Convex ℝ ((fun u : V ↦ x - u) ⁻¹' {v : V | f v ≤ (n : ℝ)})
      simpa only [Set.preimage_preimage, Function.comp_def, neg_one_smul, sub_eq_add_neg]
        using hplus.smul_preimage (-1 : ℝ)
    exact hplus.inter hminus
  rcases Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.mp hu₀IntC) with ⟨r, hr, hrsub⟩
  have hsmall : Metric.ball (0 : V) r ⊆ C n := by
    intro v hv
    have huv : u₀ + v ∈ C n := by
      apply hrsub
      simpa [Metric.mem_ball, dist_eq_norm] using hv
    have huv' : u₀ - v ∈ C n := by
      apply hrsub
      simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, add_assoc] using hv
    have hneg : -(u₀ - v) ∈ C n := hsymmC n huv'
    have hmid :
        (1 / 2 : ℝ) • (u₀ + v) + (1 / 2 : ℝ) • (-(u₀ - v)) = v := by
      module
    have hmidMem :
        (1 / 2 : ℝ) • (u₀ + v) + (1 / 2 : ℝ) • (-(u₀ - v)) ∈ C n :=
      hconvC n huv hneg (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        (show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num)
    rwa [hmid] at hmidMem
  refine ⟨r, hr, ?_, n, ?_⟩
  · intro y hy
    have hv : y - x ∈ Metric.ball (0 : V) r := by
      simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg] using hy
    have hCmem : y - x ∈ C n := hsmall hv
    have hyLe : f y ≤ (n : ℝ) := by
      simpa [C] using hCmem.1
    exact mem_withTopEffectiveDomain_iff.2 (lt_of_le_of_lt hyLe (WithTop.coe_lt_top _))
  · intro y hy
    have hv : y - x ∈ Metric.ball (0 : V) r := by
      simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg] using hy
    have hCmem : y - x ∈ C n := hsmall hv
    have hyLe : f y ≤ (n : ℝ) := by
      simpa [C] using hCmem.1
    have hyDom : y ∈ dom f :=
      mem_withTopEffectiveDomain_iff.2 (lt_of_le_of_lt hyLe (WithTop.coe_lt_top _))
    rw [← coe_withTopRealPart hyDom] at hyLe
    exact_mod_cast hyLe

/-- The directional slopes of a closed convex function at an interior effective-domain point
are uniformly bounded on the unit ball of a complete real inner-product space. -/
lemma directionalSlope_bounded_on_unitBall
    {f : V → WithTop ℝ} (hf : ClosedConvexFunction f) {x : V}
    (hx : x ∈ interior (dom f))
    {d : V → ℝ}
    (hdom :
      ∀ p : V,
        ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), x + α • p ∈ dom f)
    (hsecant :
      ∀ p : V,
        Filter.Tendsto
          (fun α : ℝ ↦
            (withTopRealPart f (x + α • p) - withTopRealPart f x) / α)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (d p))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : V, ‖p‖ ≤ 1 → |d p| ≤ C := by
  rcases exists_realPart_upperBound_ball hf hx with
    ⟨r, hr, hballDom, M, hballBound⟩
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hxBall : x ∈ Metric.ball x r := by
    simpa [Metric.mem_ball] using hr
  have hxBound : withTopRealPart f x ≤ M := hballBound x hxBall
  let C : ℝ := (M - withTopRealPart f x) / ρ
  refine ⟨C, div_nonneg (sub_nonneg.mpr hxBound) hρ.le, ?_⟩
  intro p hp
  obtain ⟨hzero, _, hadd⟩ := directionalSlope_isSublinear hf hx hdom hsecant
  have haddOpp := hadd p (-p)
  have hsum : 0 ≤ d p + d (-p) := by
    simpa [hzero] using haddOpp
  have hbound (q : V) (hq : ‖q‖ ≤ 1) : d q ≤ C := by
    have hyBall : x + ρ • q ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hnorm :
          ‖x + ρ • q - x‖ = ρ * ‖q‖ := by
        have hxq : x + ρ • q - x = ρ • q := by
          abel_nf
        rw [hxq, norm_smul, Real.norm_of_nonneg hρ.le]
      rw [hnorm]
      have hmul : ρ * ‖q‖ ≤ ρ := by
        exact mul_le_of_le_one_right hρ.le hq
      have hlt : ρ < r := by
        dsimp [ρ]
        linarith
      exact lt_of_le_of_lt hmul hlt
    have hyDom : x + ρ • q ∈ dom f := hballDom hyBall
    have hsecantBound :
        d (ρ • q) ≤ withTopRealPart f (x + ρ • q) - withTopRealPart f x := by
      simpa [sub_eq_add_neg, add_assoc] using
        (directionalSlope_le_pointDiff hf hx hdom hsecant (y := x + ρ • q) hyDom)
    have hscaled : d (ρ • q) = ρ * d q :=
      directionalSlope_smul_of_pos hsecant hρ q
    have hreal : ρ * d q ≤ M - withTopRealPart f x := by
      calc
        ρ * d q = d (ρ • q) := hscaled.symm
        _ ≤ withTopRealPart f (x + ρ • q) - withTopRealPart f x := hsecantBound
        _ ≤ M - withTopRealPart f x := by linarith [hballBound (x + ρ • q) hyBall]
    exact (le_div_iff₀ hρ).2 (by simpa [C, mul_comm] using hreal)
  have hupper : d p ≤ C := hbound p hp
  have hupperNeg : d (-p) ≤ C := by
    simpa [norm_neg] using hbound (-p) (by simpa [norm_neg] using hp)
  have hlower : -C ≤ d p := by
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- A closed convex function on the interior of its effective domain has
at least one subgradient there. -/
lemma subdifferential_nonempty_of_mem_interior
    {f : V → WithTop ℝ} (hf : ClosedConvexFunction f) {x : V}
    (hx : x ∈ interior (dom f)) :
    (∂ f(x)).Nonempty := by
  rcases exists_directionalSlope_of_mem_interior hf hx with ⟨d, hdom, hsecant⟩
  rcases directionalSlope_isSublinear hf hx hdom hsecant with ⟨hzero, hhom, hadd⟩
  rcases directionalSlope_bounded_on_unitBall hf hx hdom hsecant with ⟨B, _, hB⟩
  let zeroPMap : V →ₗ.[ℝ] ℝ := ⟨⊥, 0⟩
  obtain ⟨ℓ, _, hℓle⟩ :=
    exists_extension_of_le_sublinear zeroPMap d hhom hadd (by
      intro v
      have hv0 : (v : V) = 0 := by
        have hmem : (v : V) ∈ (⊥ : Submodule ℝ V) := by
          simpa [zeroPMap] using v.2
        rw [Submodule.mem_bot] at hmem
        exact hmem
      simp [zeroPMap, hv0, hzero])
  have hℓBall : ∀ z ∈ Metric.ball (0 : V) 1, ‖ℓ z‖ ≤ B := by
    intro z hz
    have hzNorm : ‖z‖ ≤ 1 := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    have hdz : |d z| ≤ B := hB z hzNorm
    have hdzNeg : |d (-z)| ≤ B := by
      simpa [norm_neg] using hB (-z) (by simpa [norm_neg] using hzNorm)
    have hupper : ℓ z ≤ B := le_trans (hℓle z) (abs_le.mp hdz).2
    have hnegUpper : -ℓ z ≤ B := by
      simpa using le_trans (hℓle (-z)) (abs_le.mp hdzNeg).2
    have hlower : -B ≤ ℓ z := by
      linarith
    have habs : |ℓ z| ≤ B := abs_le.mpr ⟨hlower, hupper⟩
    simpa [Real.norm_eq_abs] using habs
  obtain ⟨C, hC⟩ := LinearMap.bound_of_ball_bound zero_lt_one B ℓ hℓBall
  let L : V →L[ℝ] ℝ := ℓ.mkContinuousOfExistsBound ⟨C, hC⟩
  let z : V := (InnerProductSpace.toDual ℝ V).symm L
  have hpair : ∀ p : V, inner ℝ z p ≤ d p := by
    intro p
    calc
      inner ℝ z p = L p := by
        simpa [z] using
          (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := V) (x := p) (y := L))
      _ = ℓ p := by
        simpa [L] using (LinearMap.mkContinuousOfExistsBound_apply (f := ℓ) ⟨C, hC⟩ p)
      _ ≤ d p := hℓle p
  refine ⟨z, ?_⟩
  -- The continuous Hahn-Banach witness now matches the directional-slope criterion already proved.
  exact mem_subdifferential_of_le_directionalSlope hf hx hsecant hpair

end WithTopConvexAnalysis

end
