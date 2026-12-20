/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import ReasLib.Analysis.Convex.SupportFunction.Compact
import ReasLib.Analysis.Convex.SupportFunction.FiniteDomain
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Support function of an intersection

For two bounded convex sets in a finite-dimensional real inner product
space whose intersection has nonempty interior, the support of the
intersection at `x` is the attained minimum of the sum of the two
support functions over decompositions `x = (x + y) + (-y)`.

A ball in the intersection gives a coercive lower bound for the sum.
For compact convex sets, a minimizing decomposition gives a point
that maximizes both support pairings.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapter 3.
-/

public section

namespace SupportFunction

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A closed ball inside `K₁ ∩ K₂` gives a coercive linear lower bound
for the translated support-function sum. -/
private lemma support_function_primal_sum_lower_bound_of_closedBall_subset_inter
    {K₁ K₂ : Set E} {c x : E} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hball : Metric.closedBall c ρ ⊆ K₁ ∩ K₂) :
    ∀ y : E,
      (((inner ℝ c x - ρ * ‖x‖ + 2 * ρ * ‖y‖ : ℝ)) : EReal) ≤
        support_function_primal K₁ (x + y) + support_function_primal K₂ (-y) := by
  intro y
  let u : E := NormedSpace.normalize y
  have hu_norm_le : ‖u‖ ≤ 1 := by
    -- The normalized direction always stays in the unit closed ball.
    by_cases hy : y = 0
    · simp [u, hy]
    · simpa [u] using (NormedSpace.norm_normalize_eq_one_iff.mpr hy).le
  have hu_mem₁ : c + ρ • u ∈ K₁ := by
    have hmem : c + ρ • u ∈ Metric.closedBall c ρ := by
      -- The displaced center stays inside the radius-`ρ` closed ball because `‖u‖ ≤ 1`.
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : c + ρ • u - c = ρ • u := by
        abel_nf
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ]
      nlinarith
    exact (hball hmem).1
  have hu_mem₂ : c - ρ • u ∈ K₂ := by
    have hmem : c - ρ • u ∈ Metric.closedBall c ρ := by
      -- The opposite displaced center satisfies the same norm bound.
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : c - ρ • u - c = -(ρ • u) := by
        simp [sub_eq_add_neg, add_comm, add_left_comm, u]
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ]
      nlinarith
    exact (hball hmem).2
  have huy : inner ℝ u y = ‖y‖ := by
    -- The normalized direction pairs with `y` exactly by the norm of `y`.
    by_cases hy : y = 0
    · simp [u, hy]
    · have hsmul := NormedSpace.norm_smul_normalize y
      calc
        inner ℝ u y = inner ℝ (NormedSpace.normalize y) y := by rfl
        _ = inner ℝ (NormedSpace.normalize y) (‖y‖ • NormedSpace.normalize y) := by rw [hsmul]
        _ = ‖y‖ * inner ℝ (NormedSpace.normalize y) (NormedSpace.normalize y) := by
              rw [inner_smul_right]
        _ = ‖y‖ := by
              rw [inner_self_eq_norm_sq_to_K]
              simp [NormedSpace.norm_normalize, hy]
  have hlow_inner : -‖x‖ ≤ inner ℝ u x := by
    -- Cauchy--Schwarz bounds the `u`-component of `x` from below because `‖u‖ ≤ 1`.
    have habs : |inner ℝ u x| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
    have hlow' : -(‖u‖ * ‖x‖) ≤ inner ℝ u x := (abs_le.mp habs).1
    nlinarith [hlow', hu_norm_le, norm_nonneg x]
  have hexpand₁ :
      inner ℝ (c + ρ • u) (x + y) =
        inner ℝ c x + inner ℝ c y + ρ * inner ℝ u x + ρ * inner ℝ u y := by
    -- Expand the first translated pairing into its `x` and `y` pieces.
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_add_right]
    simp
    ring
  have hexpand₂ :
      inner ℝ (c - ρ • u) (-y) = -inner ℝ c y + ρ * inner ℝ u y := by
    -- Expand the second translated pairing and absorb the minus signs.
    rw [sub_eq_add_neg, inner_add_left, inner_neg_left, inner_neg_right,
      inner_smul_left, inner_neg_right]
    simp
  calc
    (((inner ℝ c x - ρ * ‖x‖ + 2 * ρ * ‖y‖ : ℝ)) : EReal)
        ≤ ((inner ℝ (c + ρ • u) (x + y) : ℝ) : EReal) +
            ((inner ℝ (c - ρ • u) (-y) : ℝ) : EReal) := by
              -- The explicit ball test points realize the desired coercive lower bound.
              rw [← EReal.coe_add]
              have hreal :
                  inner ℝ c x - ρ * ‖x‖ + 2 * ρ * ‖y‖ ≤
                    inner ℝ (c + ρ • u) (x + y) + inner ℝ (c - ρ • u) (-y) := by
                calc
                  inner ℝ c x - ρ * ‖x‖ + 2 * ρ * ‖y‖
                      ≤ inner ℝ c x + ρ * inner ℝ u x + 2 * ρ * ‖y‖ := by
                            nlinarith [hρ, hlow_inner]
                  _ = inner ℝ (c + ρ • u) (x + y) + inner ℝ (c - ρ • u) (-y) := by
                        rw [hexpand₁, hexpand₂, huy]
                        ring
              exact_mod_cast hreal
    _ ≤ support_function_primal K₁ (x + y) + support_function_primal K₂ (-y) := by
          exact add_le_add
            (le_support_function_of_mem hu_mem₁ ((innerₗ E).flip (x + y)))
            (le_support_function_of_mem hu_mem₂ ((innerₗ E).flip (-y)))

/-- If the intersection of two compact sets contains a closed ball of positive radius,
the sum of their translated real support values attains a global minimum. -/
private lemma exists_isMinOn_support_function_primal_sum_of_closedBall_subset_inter
    [FiniteDimensional ℝ E]
    {K₁ K₂ : Set E} (hK₁_compact : IsCompact K₁) (hK₂_compact : IsCompact K₂)
    {c x : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.closedBall c ρ ⊆ K₁ ∩ K₂) :
    ∃ yStar : E,
      IsMinOn
        (fun y : E ↦ (support_function_primal K₁ (x + y)).toReal + (support_function_primal K₂ (-y)).toReal)
        Set.univ yStar := by
  have hc_mem : c ∈ Metric.closedBall c ρ := by
    -- The center of a closed ball belongs to that ball because `ρ > 0`.
    simp [Metric.mem_closedBall, hρ.le]
  have hK₁_nonempty : K₁.Nonempty := by
    -- The common closed ball witness gives a concrete point of `K₁`.
    refine ⟨c, ?_⟩
    exact (hball hc_mem).1
  have hK₂_nonempty : K₂.Nonempty := by
    -- The same closed-ball center also belongs to `K₂`.
    refine ⟨c, ?_⟩
    exact (hball hc_mem).2
  let ψ : E → ℝ := fun y ↦ (support_function_primal K₁ (x + y)).toReal + (support_function_primal K₂ (-y)).toReal
  have hψ₁_map : Continuous fun y : E ↦ support_function_primal K₁ (x + y) := by
    -- Translate the compact-support continuity along the affine map `y ↦ x + y`.
    exact (support_function_primal_continuous_of_isCompact hK₁_compact).comp
      (continuous_const.add continuous_id)
  have hψ₂_map : Continuous fun y : E ↦ support_function_primal K₂ (-y) := by
    -- The second term is the same compact support function composed with negation.
    exact (support_function_primal_continuous_of_isCompact hK₂_compact).comp continuous_neg
  have hψ₁_finite :
      ∀ y : E, support_function_primal K₁ (x + y) ≠ ⊤ ∧ support_function_primal K₁ (x + y) ≠ ⊥ := by
    intro y
    exact mem_finite_domain_iff.mp <|
      mem_finite_domain_support_function_primal K₁ hK₁_nonempty hK₁_compact.isBounded (x + y)
  have hψ₂_finite :
      ∀ y : E, support_function_primal K₂ (-y) ≠ ⊤ ∧ support_function_primal K₂ (-y) ≠ ⊥ := by
    intro y
    exact mem_finite_domain_iff.mp <|
      mem_finite_domain_support_function_primal K₂ hK₂_nonempty hK₂_compact.isBounded (-y)
  have hψ₁_cont : Continuous fun y : E ↦ (support_function_primal K₁ (x + y)).toReal := by
    -- Compactness makes the support function continuous, and bounded nonemptiness makes it finite.
    refine ContinuousOn.comp_continuous EReal.continuousOn_toReal hψ₁_map ?_
    intro y hmem
    rcases hmem with hmem | hmem
    · exact (hψ₁_finite y).2 hmem
    · exact (hψ₁_finite y).1 hmem
  have hψ₂_cont : Continuous fun y : E ↦ (support_function_primal K₂ (-y)).toReal := by
    -- The second term is the same finite compact support function composed with negation.
    refine ContinuousOn.comp_continuous EReal.continuousOn_toReal hψ₂_map ?_
    intro y hmem
    rcases hmem with hmem | hmem
    · exact (hψ₂_finite y).2 hmem
    · exact (hψ₂_finite y).1 hmem
  have hψ_cont : Continuous ψ := by
    -- The real objective is a sum of the two continuous finite support-function terms.
    exact hψ₁_cont.add hψ₂_cont
  have hlower_real :
      ∀ y : E, inner ℝ c x - ρ * ‖x‖ + 2 * ρ * ‖y‖ ≤ ψ y := by
    intro y
    -- Convert the established `EReal` coercive bound into the real surface via `toReal`.
    have hcoercive :=
      support_function_primal_sum_lower_bound_of_closedBall_subset_inter
        (K₁ := K₁) (K₂ := K₂) (c := c) (x := x) (ρ := ρ) hρ.le hball y
    have hK₁y := hψ₁_finite y
    have hK₂y := hψ₂_finite y
    have hsum_ne_top : support_function_primal K₁ (x + y) + support_function_primal K₂ (-y) ≠ ⊤ :=
      EReal.add_ne_top hK₁y.1 hK₂y.1
    have hcoercive_real :
        ((((inner ℝ c x - ρ * ‖x‖ + 2 * ρ * ‖y‖ : ℝ)) : EReal)).toReal ≤
          (support_function_primal K₁ (x + y) + support_function_primal K₂ (-y)).toReal := by
      exact
        EReal.toReal_le_toReal hcoercive
          (EReal.coe_ne_bot (inner ℝ c x - ρ * ‖x‖ + 2 * ρ * ‖y‖ : ℝ))
          hsum_ne_top
    have hcoercive_real' :
        ((((inner ℝ c x - ρ * ‖x‖ + 2 * ρ * ‖y‖ : ℝ)) : EReal)).toReal ≤ ψ y := by
      change ((((inner ℝ c x - ρ * ‖x‖ + 2 * ρ * ‖y‖ : ℝ)) : EReal)).toReal ≤
        (support_function_primal K₁ (x + y)).toReal + (support_function_primal K₂ (-y)).toReal
      rw [← EReal.toReal_add hK₁y.1 hK₁y.2 hK₂y.1 hK₂y.2]
      exact hcoercive_real
    exact_mod_cast hcoercive_real'
  have hsublevel_bounded : Bornology.IsBounded {y : E | ψ y ≤ ψ 0} := by
    let A : ℝ := inner ℝ c x - ρ * ‖x‖
    have hA_le : A ≤ ψ 0 := by
      -- Evaluating the coercive estimate at `0` gives the baseline lower bound.
      simpa [A, ψ] using hlower_real (0 : E)
    let R : ℝ := (ψ 0 - A) / (2 * ρ)
    refine (Metric.isBounded_iff_subset_closedBall (0 : E)).2 ?_
    refine ⟨R, ?_⟩
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hbound : A + 2 * ρ * ‖y‖ ≤ ψ 0 := (hlower_real y).trans hy
    have hden : 0 < 2 * ρ := by
      nlinarith
    have hnorm_mul : (2 * ρ) * ‖y‖ ≤ ψ 0 - A := by
      nlinarith
    have hnorm : ‖y‖ ≤ R := by
      dsimp [R]
      exact (le_div_iff₀ hden).2 (by simpa [mul_comm] using hnorm_mul)
    simpa using hnorm
  obtain ⟨yStar, hyStar⟩ := hψ_cont.exists_forall_le_of_isBounded (0 : E) hsublevel_bounded
  -- The extreme-value theorem on the bounded sublevel set packages the desired global minimizer.
  refine ⟨yStar, ?_⟩
  simpa [ψ, isMinOn_univ_iff] using hyStar

/-- If every active support point at `u` has directional slope strictly
below `a`, then the support function admits a strict linear upper bound near `u` in direction
`d`. -/
private lemma support_function_primal_local_upper_linearization_of_active_face_real
    [FiniteDimensional ℝ E]
    {K : Set E} (hK_compact : IsCompact K) (hK_nonempty : K.Nonempty)
    {u d : E} {a : ℝ}
    (ha : ∀ g ∈ {g : E | g ∈ K ∧ inner ℝ g u = (support_function_primal K u).toReal}, inner ℝ g d < a) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε →
      (support_function_primal K (u + t • d)).toReal < (support_function_primal K u).toReal + t * a := by
  have hcont_u : ContinuousOn (fun z : E ↦ inner ℝ z u) K := by
    fun_prop
  obtain ⟨uMax, huMax, hmax_u⟩ := hK_compact.exists_isMaxOn hK_nonempty hcont_u
  have hmax_uE :
      IsMaxOn (fun z : E ↦ (((inner ℝ z u : ℝ)) : EReal)) K uMax := by
    intro z hz
    show (((inner ℝ z u : ℝ)) : EReal) ≤ (((inner ℝ uMax u : ℝ)) : EReal)
    exact_mod_cast hmax_u hz
  have hξu :
      support_function_primal K u = ((inner ℝ uMax u : ℝ) : EReal) :=
    support_function_eq_of_isGreatest_image _ ((innerₗ E).flip _)
      ⟨⟨_, huMax, rfl⟩, by
        rintro _ ⟨z, hz, rfl⟩
        exact hmax_uE hz⟩
  have hξu_real : (support_function_primal K u).toReal = inner ℝ uMax u := by
    rw [hξu, EReal.toReal_coe]
  let F : Set E := {g : E | g ∈ K ∧ inner ℝ g u = (support_function_primal K u).toReal}
  have hF_nonempty : F.Nonempty :=
    (support_function_primal_active_face_nonempty_compact
      (K := K) hK_compact hK_nonempty).1
  have hF_compact : IsCompact F :=
    (support_function_primal_active_face_nonempty_compact
      (K := K) hK_compact hK_nonempty).2
  let slope : E → ℝ := fun g ↦ inner ℝ g d
  have hcont_slope_F : ContinuousOn slope F := by
    dsimp [slope]
    fun_prop
  obtain ⟨gFace, hgFace, hmax_face⟩ :=
    hF_compact.exists_isMaxOn hF_nonempty hcont_slope_F
  have hmax_face_lt : slope gFace < a := ha gFace hgFace
  let b : ℝ := (slope gFace + a) / 2
  have hb_lt : b < a := by
    dsimp [b]
    linarith
  have hF_subset_open :
      F ⊆ {g : E | slope g < b} := by
    intro g hg
    have hg_le : slope g ≤ slope gFace := hmax_face hg
    have hface_lt_mid : slope gFace < b := by
      dsimp [b]
      linarith
    exact lt_of_le_of_lt hg_le hface_lt_mid
  have hopen : IsOpen {g : E | slope g < b} := by
    dsimp [slope, b]
    exact isOpen_lt (by fun_prop) continuous_const
  let C : Set E := K \ {g : E | slope g < b}
  have hC_compact : IsCompact C := by
    -- The complement of the open slope neighborhood is compact inside `K`.
    dsimp [C]
    exact hK_compact.inter_right hopen.isClosed_compl
  have hcont_slope_K : ContinuousOn slope K := by
    dsimp [slope]
    fun_prop
  obtain ⟨gSlope, hgSlope, hmax_slope⟩ :=
    hK_compact.exists_isMaxOn hK_nonempty hcont_slope_K
  let qBound : ℝ := max 0 (slope gSlope - a)
  have hqBound_nonneg : 0 ≤ qBound := by
    dsimp [qBound]
    exact le_max_left _ _
  have hqBound_ge :
      ∀ g ∈ K, slope g - a ≤ qBound := by
    intro g hg
    have hg_le : slope g ≤ slope gSlope := hmax_slope hg
    calc
      slope g - a ≤ slope gSlope - a := by
        linarith
      _ ≤ qBound := by
        dsimp [qBound]
        exact le_max_right _ _
  by_cases hC_empty : C = ∅
  · have h_one_pos : (0 : ℝ) < 1 := by
      norm_num
    refine ⟨1, h_one_pos, ?_⟩
    intro t ht_pos htε
    have hcont_ut : ContinuousOn (fun z : E ↦ inner ℝ z (u + t • d)) K := by
      fun_prop
    obtain ⟨w, hwK, hmax_w⟩ := hK_compact.exists_isMaxOn hK_nonempty hcont_ut
    have hmax_wE :
        IsMaxOn (fun z : E ↦ (((inner ℝ z (u + t • d) : ℝ)) : EReal)) K w := by
      intro z hz
      show (((inner ℝ z (u + t • d) : ℝ)) : EReal) ≤
        (((inner ℝ w (u + t • d) : ℝ)) : EReal)
      exact_mod_cast hmax_w hz
    have hξut :
        support_function_primal K (u + t • d) = ((inner ℝ w (u + t • d) : ℝ) : EReal) :=
      support_function_eq_of_isGreatest_image _ ((innerₗ E).flip _)
        ⟨⟨_, hwK, rfl⟩, by
          rintro _ ⟨z, hz, rfl⟩
          exact hmax_wE hz⟩
    have hξut_real : (support_function_primal K (u + t • d)).toReal = inner ℝ w (u + t • d) := by
      rw [hξut, EReal.toReal_coe]
    have hw_open : w ∈ {g : E | slope g < b} := by
      by_contra hw_not
      have hwC : w ∈ C := ⟨hwK, hw_not⟩
      simp [C, hC_empty] at hwC
    have hw_u_le : inner ℝ w u ≤ (support_function_primal K u).toReal := by
      rw [hξu_real]
      exact hmax_u hwK
    have hw_slope_lt : slope w < b := hw_open
    have hsum_lt :
        inner ℝ w u + t * slope w < (support_function_primal K u).toReal + t * b := by
      have hmul_lt : t * slope w < t * b := by
        exact mul_lt_mul_of_pos_left hw_slope_lt ht_pos
      linarith
    calc
      (support_function_primal K (u + t • d)).toReal = inner ℝ w u + t * slope w := by
        rw [hξut_real, inner_add_right, inner_smul_right]
      _ < (support_function_primal K u).toReal + t * b := hsum_lt
      _ < (support_function_primal K u).toReal + t * a := by
        nlinarith [ht_pos, hb_lt]
  · have hC_nonempty : C.Nonempty := Set.nonempty_iff_ne_empty.mpr hC_empty
    have hcont_C : ContinuousOn (fun z : E ↦ inner ℝ z u) C := by
      fun_prop
    obtain ⟨gC, hgC, hmax_C⟩ := hC_compact.exists_isMaxOn hC_nonempty hcont_C
    have hgC_not_active : gC ∉ F := by
      intro hgF
      have hgOpen : gC ∈ {g : E | slope g < b} := hF_subset_open hgF
      exact hgC.2 hgOpen
    have hgC_le : inner ℝ gC u ≤ (support_function_primal K u).toReal := by
      rw [hξu_real]
      exact hmax_u hgC.1
    have hgC_ne : inner ℝ gC u ≠ (support_function_primal K u).toReal := by
      intro hEq
      exact hgC_not_active ⟨hgC.1, hEq⟩
    have hgC_lt : inner ℝ gC u < (support_function_primal K u).toReal := lt_of_le_of_ne hgC_le hgC_ne
    let δ : ℝ := (support_function_primal K u).toReal - inner ℝ gC u
    have hδ_pos : 0 < δ := sub_pos.mpr hgC_lt
    have hδ : ∀ g ∈ C, inner ℝ g u ≤ (support_function_primal K u).toReal - δ := by
      intro g hg
      have hg_le : inner ℝ g u ≤ inner ℝ gC u := hmax_C hg
      dsimp [δ]
      linarith
    let ε : ℝ := min 1 (δ / (qBound + 1))
    have hε_pos : 0 < ε := by
      refine lt_min (by positivity) ?_
      have hden : 0 < qBound + 1 := by
        linarith
      exact div_pos hδ_pos hden
    refine ⟨ε, hε_pos, ?_⟩
    intro t ht_pos htε
    have hcont_ut : ContinuousOn (fun z : E ↦ inner ℝ z (u + t • d)) K := by
      fun_prop
    obtain ⟨w, hwK, hmax_w⟩ := hK_compact.exists_isMaxOn hK_nonempty hcont_ut
    have hmax_wE :
        IsMaxOn (fun z : E ↦ (((inner ℝ z (u + t • d) : ℝ)) : EReal)) K w := by
      intro z hz
      show (((inner ℝ z (u + t • d) : ℝ)) : EReal) ≤
        (((inner ℝ w (u + t • d) : ℝ)) : EReal)
      exact_mod_cast hmax_w hz
    have hξut :
        support_function_primal K (u + t • d) = ((inner ℝ w (u + t • d) : ℝ) : EReal) :=
      support_function_eq_of_isGreatest_image _ ((innerₗ E).flip _)
        ⟨⟨_, hwK, rfl⟩, by
          rintro _ ⟨z, hz, rfl⟩
          exact hmax_wE hz⟩
    have hξut_real : (support_function_primal K (u + t • d)).toReal = inner ℝ w (u + t • d) := by
      rw [hξut, EReal.toReal_coe]
    by_cases hw_open : w ∈ {g : E | slope g < b}
    · have hw_u_le : inner ℝ w u ≤ (support_function_primal K u).toReal := by
        rw [hξu_real]
        exact hmax_u hwK
      have hw_slope_lt : slope w < b := hw_open
      have hsum_lt :
          inner ℝ w u + t * slope w < (support_function_primal K u).toReal + t * b := by
        have hmul_lt : t * slope w < t * b := by
          exact mul_lt_mul_of_pos_left hw_slope_lt ht_pos
        linarith
      calc
        (support_function_primal K (u + t • d)).toReal = inner ℝ w u + t * slope w := by
          rw [hξut_real, inner_add_right, inner_smul_right]
        _ < (support_function_primal K u).toReal + t * b := hsum_lt
        _ < (support_function_primal K u).toReal + t * a := by
          nlinarith [ht_pos, hb_lt]
    · have hwC : w ∈ C := ⟨hwK, hw_open⟩
      have ht_small : t < δ / (qBound + 1) := by
        exact lt_of_lt_of_le htε (min_le_right _ _)
      have hden : 0 < qBound + 1 := by
        linarith
      have ht_mul : t * qBound < δ := by
        have ht_mul' : t * (qBound + 1) < δ := by
          exact (lt_div_iff₀ hden).mp ht_small
        nlinarith [ht_mul', hqBound_nonneg, ht_pos]
      have hw_slope_bound : slope w - a ≤ qBound := hqBound_ge w hwK
      have hw_u_gap : inner ℝ w u ≤ (support_function_primal K u).toReal - δ := hδ w hwC
      have ht_aux : t * (slope w - a) < δ := by
        nlinarith [ht_mul, hw_slope_bound, ht_pos]
      calc
        (support_function_primal K (u + t • d)).toReal = inner ℝ w u + t * slope w := by
          rw [hξut_real, inner_add_right, inner_smul_right]
        _ = (inner ℝ w u + t * a) + t * (slope w - a) := by
          ring
        _ < ((support_function_primal K u).toReal - δ + t * a) + δ := by
          nlinarith
        _ = (support_function_primal K u).toReal + t * a := by
          ring

/-- A real minimizer of the translated support sum on compact convex
sets yields a common active support point. -/
lemma exists_common_active_point_of_isMinOn_support_function_primal_sum
    [FiniteDimensional ℝ E]
    {K₁ K₂ : Set E}
    (hK₁_compact : IsCompact K₁) (hK₁_nonempty : K₁.Nonempty)
    (hK₂_compact : IsCompact K₂) (hK₂_nonempty : K₂.Nonempty)
    (hK₁_convex : Convex ℝ K₁) (hK₂_convex : Convex ℝ K₂)
    {x yStar : E}
    (hyStar :
      IsMinOn
        (fun y : E ↦ (support_function_primal K₁ (x + y)).toReal + (support_function_primal K₂ (-y)).toReal)
        Set.univ yStar) :
    ∃ g, g ∈ K₁ ∩ K₂ ∧
      inner ℝ g (x + yStar) = (support_function_primal K₁ (x + yStar)).toReal ∧
      inner ℝ g (-yStar) = (support_function_primal K₂ (-yStar)).toReal := by
  let F₁ : Set E := {g : E | g ∈ K₁ ∧ inner ℝ g (x + yStar) = (support_function_primal K₁ (x + yStar)).toReal}
  let F₂ : Set E := {g : E | g ∈ K₂ ∧ inner ℝ g (-yStar) = (support_function_primal K₂ (-yStar)).toReal}
  have hF₁_nonempty : F₁.Nonempty :=
    (support_function_primal_active_face_nonempty_compact
      (K := K₁) hK₁_compact hK₁_nonempty).1
  have hF₂_nonempty : F₂.Nonempty :=
    (support_function_primal_active_face_nonempty_compact
      (K := K₂) hK₂_compact hK₂_nonempty).1
  have hF₁_compact : IsCompact F₁ :=
    (support_function_primal_active_face_nonempty_compact
      (K := K₁) hK₁_compact hK₁_nonempty).2
  have hF₂_compact : IsCompact F₂ :=
    (support_function_primal_active_face_nonempty_compact
      (K := K₂) hK₂_compact hK₂_nonempty).2
  have hF₁_convex : Convex ℝ F₁ :=
    support_function_primal_active_face_convex (K := K₁) hK₁_convex
  have hF₂_convex : Convex ℝ F₂ :=
    support_function_primal_active_face_convex (K := K₂) hK₂_convex
  have hfaces_inter : ∃ g, g ∈ F₁ ∩ F₂ := by
    by_contra hinter
    have hdisj : Disjoint F₁ F₂ := by
      rw [Set.disjoint_iff_inter_eq_empty]
      exact Set.eq_empty_iff_forall_notMem.2 fun g hg ↦ hinter ⟨g, hg⟩
    obtain ⟨f, u, v, hF₁_lt, huv, hF₂_lt⟩ :=
      geometric_hahn_banach_compact_closed
        hF₁_convex hF₁_compact hF₂_convex hF₂_compact.isClosed hdisj
    let d : E := (InnerProductSpace.toDual ℝ E).symm f
    let a : ℝ := (u + v) / 2
    have hF₁_dir : ∀ g ∈ F₁, inner ℝ g d < a := by
      intro g hg
      have hg_lt : f g < u := hF₁_lt g hg
      have hu_mid : u < a := by
        dsimp [a]
        linarith
      have : inner ℝ d g < a := by
        simpa [d] using hg_lt.trans hu_mid
      simpa [real_inner_comm] using this
    have hF₂_dir : ∀ g ∈ F₂, inner ℝ g (-d) < -a := by
      intro g hg
      have hg_gt : v < f g := hF₂_lt g hg
      have ha_v : a < v := by
        dsimp [a]
        linarith
      have : a < inner ℝ d g := by
        simpa [d] using ha_v.trans hg_gt
      have : inner ℝ g d > a := by
        simpa [real_inner_comm] using this
      simpa [inner_neg_right] using neg_lt_neg this
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ :=
      support_function_primal_local_upper_linearization_of_active_face_real
        (K := K₁) hK₁_compact hK₁_nonempty
        (u := x + yStar) (d := d) (a := a) hF₁_dir
    obtain ⟨ε₂, hε₂_pos, hε₂⟩ :=
      support_function_primal_local_upper_linearization_of_active_face_real
        (K := K₂) hK₂_compact hK₂_nonempty
        (u := -yStar) (d := -d) (a := -a) hF₂_dir
    let t : ℝ := min ε₁ ε₂ / 2
    have ht_pos : 0 < t := by
      dsimp [t]
      have : 0 < min ε₁ ε₂ := lt_min hε₁_pos hε₂_pos
      linarith
    have ht₁ : t < ε₁ := by
      dsimp [t]
      have hmin_pos : 0 < min ε₁ ε₂ := lt_min hε₁_pos hε₂_pos
      have hhalf_lt : min ε₁ ε₂ / 2 < min ε₁ ε₂ := by
        linarith
      exact lt_of_lt_of_le hhalf_lt (min_le_left _ _)
    have ht₂ : t < ε₂ := by
      dsimp [t]
      have hmin_pos : 0 < min ε₁ ε₂ := lt_min hε₁_pos hε₂_pos
      have hhalf_lt : min ε₁ ε₂ / 2 < min ε₁ ε₂ := by
        linarith
      exact lt_of_lt_of_le hhalf_lt (min_le_right _ _)
    have hterm₁ :
        (support_function_primal K₁ (x + (yStar + t • d))).toReal <
          (support_function_primal K₁ (x + yStar)).toReal + t * a := by
      -- The separator direction strictly lowers the first support term.
      simpa [add_assoc, add_left_comm, add_comm] using hε₁ t ht_pos ht₁
    have hterm₂ :
        (support_function_primal K₂ (-(yStar + t • d))).toReal <
          (support_function_primal K₂ (-yStar)).toReal + t * (-a) := by
      -- The opposite direction strictly lowers the second support term.
      simpa [add_assoc, add_left_comm, add_comm, smul_neg, sub_eq_add_neg] using hε₂ t ht_pos ht₂
    have hdecrease :
        (support_function_primal K₁ (x + (yStar + t • d))).toReal + (support_function_primal K₂ (-(yStar + t • d))).toReal <
          (support_function_primal K₁ (x + yStar)).toReal + (support_function_primal K₂ (-yStar)).toReal := by
      linarith
    have hyStar_le :=
      (isMinOn_univ_iff.mp hyStar) (yStar + t • d)
    exact (not_lt_of_ge hyStar_le) hdecrease
  rcases hfaces_inter with ⟨g, hgF₁, hgF₂⟩
  exact ⟨g, ⟨hgF₁.1, hgF₂.1⟩, hgF₁.2, hgF₂.2⟩

-- Proof sketch: first reduce to the compact convex closures `closure Q₁` and `closure Q₂`,
-- because support functions are closure-invariant. The easy inequality
-- `support_function_primal (Q₁ ∩ Q₂) x ≤ ...` comes from testing against any common point of the
-- intersection. The remaining steps are to prove coercive attainment for the
-- translated-sum objective using the interior-ball witness, then show that a minimizing point has
-- intersecting active support faces, which yields the reverse inequality.
/-- For bounded convex sets `Q₁` and `Q₂` with nonempty interior intersection in a
finite-dimensional real inner-product space, the support value of `Q₁ ∩ Q₂` at `x` is the
attained minimum over `y` of the sum of the support values of `Q₁` at `x + y` and `Q₂` at `-y`. -/
theorem support_function_primal_inter_isLeast_add
    [FiniteDimensional ℝ E]
    {Q₁ Q₂ : Set E}
    (hQ₁_bounded : Bornology.IsBounded Q₁) (hQ₁_convex : Convex ℝ Q₁)
    (hQ₂_bounded : Bornology.IsBounded Q₂) (hQ₂_convex : Convex ℝ Q₂)
    (hQ_int : (interior (Q₁ ∩ Q₂)).Nonempty) (x : E) :
    IsLeast
      (Set.range fun y : E ↦ support_function_primal Q₁ (x + y) + support_function_primal Q₂ (-y))
      (support_function_primal (Q₁ ∩ Q₂) x) := by
  let φ : E → EReal := fun y ↦ support_function_primal Q₁ (x + y) + support_function_primal Q₂ (-y)
  have hlower : ∀ y : E, support_function_primal (Q₁ ∩ Q₂) x ≤ φ y := by
    intro y
    -- Every common point of `Q₁ ∩ Q₂` gives a pointwise lower bound for the translated sum.
    rw [support_function_primal_apply_eq_sSup]
    refine sSup_le ?_
    rintro _ ⟨g, hg, rfl⟩
    have hg₁ : g ∈ Q₁ := hg.1
    have hg₂ : g ∈ Q₂ := hg.2
    calc
      ((inner ℝ g x : ℝ) : EReal)
          = ((inner ℝ g (x + y) : ℝ) : EReal) + ((inner ℝ g (-y) : ℝ) : EReal) := by
              rw [← EReal.coe_add]
              congr 1
              rw [inner_add_right, inner_neg_right]
              ring
      _ ≤ support_function_primal Q₁ (x + y) + support_function_primal Q₂ (-y) := by
            exact add_le_add
              (le_support_function_of_mem hg₁ ((innerₗ E).flip (x + y)))
              (le_support_function_of_mem hg₂ ((innerₗ E).flip (-y)))
  let K₁ : Set E := closure Q₁
  let K₂ : Set E := closure Q₂
  have hξK₁ : support_function_primal K₁ = support_function_primal Q₁ := by
    exact (support_function_eq_support_function_closure Q₁).symm
  have hξK₂ : support_function_primal K₂ = support_function_primal Q₂ := by
    exact (support_function_eq_support_function_closure Q₂).symm
  have hξ_inter :
      support_function_primal (closure (Q₁ ∩ Q₂)) = support_function_primal (Q₁ ∩ Q₂) := by
    exact (support_function_eq_support_function_closure (Q₁ ∩ Q₂)).symm
  have hK_int : (interior (K₁ ∩ K₂)).Nonempty := by
    -- Passing to closures only enlarges the intersection, so the interior witness persists.
    refine Set.Nonempty.mono ?_ hQ_int
    exact interior_mono <| Set.inter_subset_inter subset_closure subset_closure
  rcases hK_int with ⟨c, hc⟩
  rcases Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hc) with ⟨r, hr, hball_open⟩
  have hclosedBall :
      Metric.closedBall c (r / 2) ⊆ K₁ ∩ K₂ := by
    -- Shrinking the interior ball lets us work with a closed ball inside the compact closures.
    intro y hy
    exact interior_subset (hball_open (Metric.closedBall_subset_ball (by linarith) hy))
  have hK₁_compact : IsCompact K₁ := by
    -- Closure of a bounded set is compact in finite dimensions.
    simpa [K₁] using hQ₁_bounded.isCompact_closure
  have hK₂_compact : IsCompact K₂ := by
    -- The same compactness package applies to `K₂`.
    simpa [K₂] using hQ₂_bounded.isCompact_closure
  obtain ⟨yStar, hyStar⟩ :=
    exists_isMinOn_support_function_primal_sum_of_closedBall_subset_inter
      (K₁ := K₁) (K₂ := K₂) hK₁_compact hK₂_compact
      (c := c) (x := x) (ρ := r / 2) (by linarith) hclosedBall
  have hK₁_nonempty : K₁.Nonempty := ⟨c, (interior_subset hc).1⟩
  have hK₂_nonempty : K₂.Nonempty := ⟨c, (interior_subset hc).2⟩
  have hK₁_convex : Convex ℝ K₁ := by
    simpa [K₁] using hQ₁_convex.closure
  have hK₂_convex : Convex ℝ K₂ := by
    simpa [K₂] using hQ₂_convex.closure
  obtain ⟨g, hgK, hg₁, hg₂⟩ :=
    exists_common_active_point_of_isMinOn_support_function_primal_sum
      (K₁ := K₁) (K₂ := K₂)
      hK₁_compact hK₁_nonempty hK₂_compact hK₂_nonempty
      hK₁_convex hK₂_convex hyStar
  have hg_closure_inter : g ∈ closure (Q₁ ∩ Q₂) := by
    rcases hQ_int with ⟨z, hz_int⟩
    have hz₁ : z ∈ interior Q₁ := interior_mono Set.inter_subset_left hz_int
    have hz₂ : z ∈ interior Q₂ := interior_mono Set.inter_subset_right hz_int
    have hg₁_closure : g ∈ closure Q₁ := by
      simpa [K₁] using hgK.1
    have hg₂_closure : g ∈ closure Q₂ := by
      simpa [K₂] using hgK.2
    have hseg₁ : openSegment ℝ g z ⊆ Q₁ := by
      exact
        (hQ₁_convex.openSegment_closure_interior_subset_interior hg₁_closure hz₁).trans
          interior_subset
    have hseg₂ : openSegment ℝ g z ⊆ Q₂ := by
      exact
        (hQ₂_convex.openSegment_closure_interior_subset_interior hg₂_closure hz₂).trans
          interior_subset
    have hseg : openSegment ℝ g z ⊆ Q₁ ∩ Q₂ := by
      intro y hy
      exact ⟨hseg₁ hy, hseg₂ hy⟩
    refine closure_mono hseg ?_
    exact segment_subset_closure_openSegment (left_mem_segment ℝ g z)
  have hK₁_fin := mem_finite_domain_iff.mp <|
    mem_finite_domain_support_function_primal K₁ hK₁_nonempty hK₁_compact.isBounded (x + yStar)
  have hK₂_fin := mem_finite_domain_iff.mp <|
    mem_finite_domain_support_function_primal K₂ hK₂_nonempty hK₂_compact.isBounded (-yStar)
  have hsum_ne_top :
      support_function_primal K₁ (x + yStar) + support_function_primal K₂ (-yStar) ≠ ⊤ :=
    EReal.add_ne_top hK₁_fin.1 hK₂_fin.1
  have hsum_ne_bot :
      support_function_primal K₁ (x + yStar) + support_function_primal K₂ (-yStar) ≠ ⊥ :=
    (EReal.add_ne_bot_iff).2 ⟨hK₁_fin.2, hK₂_fin.2⟩
  have hvalue :
      support_function_primal K₁ (x + yStar) + support_function_primal K₂ (-yStar) = ((inner ℝ g x : ℝ) : EReal) := by
    -- The common active point rewrites the compact-closure objective to the exposed pairing.
    calc
      support_function_primal K₁ (x + yStar) + support_function_primal K₂ (-yStar)
          = ((((support_function_primal K₁ (x + yStar) + support_function_primal K₂ (-yStar)).toReal : ℝ)) : EReal) := by
              rw [EReal.coe_toReal hsum_ne_top hsum_ne_bot]
      _ = (((support_function_primal K₁ (x + yStar)).toReal + (support_function_primal K₂ (-yStar)).toReal : ℝ) : EReal) := by
            rw [EReal.toReal_add hK₁_fin.1 hK₁_fin.2 hK₂_fin.1 hK₂_fin.2]
      _ = ((inner ℝ g (x + yStar) + inner ℝ g (-yStar) : ℝ) : EReal) := by
            rw [hg₁, hg₂, EReal.coe_add]
      _ = ((inner ℝ g x : ℝ) : EReal) := by
            congr 1
            rw [inner_add_right, inner_neg_right]
            ring
  have hupper : ((inner ℝ g x : ℝ) : EReal) ≤ support_function_primal (Q₁ ∩ Q₂) x := by
    have hupper_closure :
        ((inner ℝ g x : ℝ) : EReal) ≤ support_function_primal (closure (Q₁ ∩ Q₂)) x :=
      le_support_function_of_mem hg_closure_inter ((innerₗ E).flip x)
    rw [hξ_inter] at hupper_closure
    exact hupper_closure
  have hvalueφ : φ yStar = ((inner ℝ g x : ℝ) : EReal) := by
    calc
      φ yStar = support_function_primal K₁ (x + yStar) + support_function_primal K₂ (-yStar) :=
        congrArg₂ (· + ·) (congrFun hξK₁.symm _) (congrFun hξK₂.symm _)
      _ = _ := hvalue
  have hstar_eq : φ yStar = support_function_primal (Q₁ ∩ Q₂) x := by
    have hlower_star : support_function_primal (Q₁ ∩ Q₂) x ≤ φ yStar := hlower yStar
    refine le_antisymm ?_ hlower_star
    rw [hvalueφ]
    exact hupper
  refine ⟨⟨yStar, hstar_eq⟩, ?_⟩
  intro z
  rintro ⟨y, rfl⟩
  calc
    support_function_primal (Q₁ ∩ Q₂) x ≤ φ y := hlower y
    _ = support_function_primal Q₁ (x + y) + support_function_primal Q₂ (-y) := rfl

end SupportFunction

end
