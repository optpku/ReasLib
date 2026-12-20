/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.IntrinsicInterior
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Abel

/-!
# Relative interior of the effective domain

Translating an effective domain by the negative of a relative-interior point makes zero an
interior point in the direction space of its affine span. For a convex extended-real-valued
function, finiteness at one relative-interior point implies that the function never takes
the value `⊥` on its effective domain.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 3.
-/

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Translation of the effective domain by an intrinsic-interior point has zero in its interior
when viewed in the direction space of the affine span. -/
lemma translatedEffectiveDomainZero_mem_interior
    (f : E → EReal) (x : E) (hx : x ∈ intrinsicInterior ℝ (effective_domain f)) :
    (0 : (affineSpan ℝ (effective_domain f)).direction) ∈
      interior
        {v : (affineSpan ℝ (effective_domain f)).direction | x + (v : E) ∈ effective_domain f} := by
  rcases (mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset).1 hx with
    ⟨hx_aff, ε, hε, hεsub⟩
  -- A metric ball around `0` in the direction space maps into the closed-ball neighborhood around
  -- `x` guaranteed by the intrinsic-interior characterization.
  refine mem_interior_iff_mem_nhds.2 <|
    Filter.mem_of_superset (Metric.ball_mem_nhds _ hε) ?_
  intro v hv
  have hxv_aff : x + (v : E) ∈ affineSpan ℝ (effective_domain f) := by
    simpa [add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction
        (s := affineSpan ℝ (effective_domain f)) v.property hx_aff
  have hxv_ball : x + (v : E) ∈ Metric.closedBall x ε := by
    change dist (x + (v : E)) x ≤ ε
    have hv0 : dist (v : E) 0 < ε := by
      change dist v 0 < ε
      exact hv
    have hv' : dist (x + (v : E)) x < ε := by
      calc
        dist (x + (v : E)) x = dist (v : E) 0 := by
          simp [dist_eq_norm, sub_eq_add_neg, add_assoc]
        _ < ε := hv0
    exact le_of_lt hv'
  exact hεsub ⟨hxv_ball, hxv_aff⟩

/-- For a convex extended-real-valued function, exclusion of bottom at an intrinsic-interior
point of the effective domain implies exclusion of bottom throughout the effective domain. -/
lemma neBot_on_effectiveDomain_of_neBot_at_relativeInterior
    (f : E → EReal) (x : E) (hconv : is_convex_function f)
    (hx : x ∈ intrinsicInterior ℝ (effective_domain f)) (hfx : f x ≠ ⊥) :
    ∀ y ∈ effective_domain f, f y ≠ ⊥ := by
  intro y hy hfy
  let P : Submodule ℝ E := (affineSpan ℝ (effective_domain f)).direction
  have hx_aff : x ∈ affineSpan ℝ (effective_domain f) := by
    exact (mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset.1 hx).1
  have hy_aff : y ∈ affineSpan ℝ (effective_domain f) := by
    exact subset_affineSpan ℝ (effective_domain f) hy
  let v : P := ⟨y - x, by
    simpa using (affineSpan ℝ (effective_domain f)).vsub_mem_direction hy_aff hx_aff⟩
  have hzero_int :
      (0 : P) ∈ interior {w : P | x + (w : E) ∈ effective_domain f} :=
    translatedEffectiveDomainZero_mem_interior f x hx
  rcases Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hzero_int) with ⟨ε, hε, hball⟩
  by_cases hv : v = 0
  · -- If the translated direction vanishes, then `y = x`, contradicting `f x ≠ ⊥`.
    have hxy : y = x := by
      have hv' : (v : E) = 0 := by
        simpa [v] using congrArg (fun w : P => (w : E)) hv
      exact sub_eq_zero.mp <| by simpa [v] using hv'
    subst hxy
    exact hfx hfy
  · let t : ℝ := min 1 (ε / (‖v‖ + 1))
    have ht_pos : 0 < t := by
      dsimp [t]
      refine lt_min zero_lt_one ?_
      positivity
    have ht_nonneg : 0 ≤ t := ht_pos.le
    have hnorm_lt : ‖(-t) • v‖ < ε := by
      have hle : t ≤ ε / (‖v‖ + 1) := by
        dsimp [t]
        exact min_le_right _ _
      have hden : 0 < ‖v‖ + 1 := by positivity
      have hscaled : t * (‖v‖ + 1) ≤ ε := by
        have hmul := mul_le_mul_of_nonneg_right hle hden.le
        calc
          t * (‖v‖ + 1) ≤ (ε / (‖v‖ + 1)) * (‖v‖ + 1) := hmul
          _ = ε := by field_simp [hden.ne']
      have hlt_aux : t * ‖v‖ < t * (‖v‖ + 1) := by
        nlinarith [ht_pos]
      have htv : t * ‖v‖ < ε := lt_of_lt_of_le hlt_aux hscaled
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg] using htv
    have hw_mem : (-t) • v ∈ Metric.ball (0 : P) ε := by
      simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, neg_smul] using hnorm_lt
    -- Step outside `x` in the direction away from `y` while staying inside the effective domain.
    have hz_mem : x + (((-t) • v : P) : E) ∈ effective_domain f := hball hw_mem
    let z : E := x + (((-t) • v : P) : E)
    let θ : ℝ := t / (1 + t)
    have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp [θ]
      constructor
      · positivity
      · have ht1 : 0 < 1 + t := by positivity
        have htt : t < 1 + t := by linarith
        exact (div_lt_one ht1).2 htt
    have hz_epi : f z ≤ ((f z).toReal : EReal) := by
      exact EReal.le_coe_toReal (ne_of_lt (by simpa [z, effective_domain] using hz_mem))
    -- Rewrite `x` as a strict convex combination of `y` and the nearby point `z`.
    have hx_combo : x = θ • y + (1 - θ) • z := by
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
      simpa [θ, z, v] using hx_combo'
    have hepigraph : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
      simpa [is_convex_function] using hconv
    have hbelow (R : ℝ) : f x ≤ (R : EReal) := by
      let ry : ℝ := (R - (1 - θ) * (f z).toReal) / θ
      have hy_epi : ((y, ry) : E × ℝ) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
        simp [ry, hfy]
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
        exact hpair ▸ hcombo_mem
      exact hxR_mem
    -- Since the epigraph contains `(x, R)` for every real `R`, the value at `x` must be `⊥`.
    have hbot : f x = ⊥ := by
      rw [EReal.eq_bot_iff_forall_lt]
      intro R
      have hltR : (R - 1 : ℝ) < R := by linarith
      exact lt_of_le_of_lt (hbelow (R - 1)) (by exact_mod_cast hltR)
    exact hfx hbot

end
