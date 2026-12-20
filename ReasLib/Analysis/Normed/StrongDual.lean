/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren, Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Filter.Extr
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Compact

/-!
# Norms and norm attainment in the real continuous dual

The norm of a continuous real-linear functional is the supremum of its
signed evaluations on the closed unit ball or unit sphere, and also
of its absolute evaluations on the sphere. In finite dimensions the
supremum on the closed unit ball is attained. The points that attain it
are the primal counterparts of the functional, and they lie on the
unit sphere when the functional is nonzero.

The module also gives the operator norm of a dual-valued linear map
as a supremum over two unit spheres, a limit rule for pairings with
convergent functionals and points, and the decomposition of a functional
on a product with the real line.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 3, 4, 10, and 14.
* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 7.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapters 4, 6, and 7.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 12.
-/

@[expose] public section

universe u

open Bornology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The operator norm of a continuous real-linear functional `F` is the supremum of
`|F v|` over the unit sphere of its domain. -/
theorem StrongDual.norm_eq_sSup_abs_apply_sphere (F : StrongDual ℝ E) :
    ‖F‖ = sSup ((fun v : E ↦ |F v|) '' Metric.sphere (0 : E) 1) := by
  simpa [Real.norm_eq_abs] using F.sSup_sphere_eq_norm.symm

/-- For every `δ > 0`, a continuous real-linear functional `F` admits a positive radius
`ε` such that its operator norm satisfies `‖F‖ ≤ δ / ε`. -/
theorem StrongDual.exists_pos_opNorm_le_div (F : StrongDual ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ‖F‖ ≤ δ / ε := by
  obtain ⟨C, hC, hC_bound⟩ := F.bound
  refine ⟨δ / C, div_pos hδ hC, ?_⟩
  calc
    ‖F‖ ≤ C := F.opNorm_le_bound hC.le hC_bound
    _ = δ / (δ / C) := (div_div_cancel₀ hδ.ne').symm

/-- An affine line of continuous real-linear functionals is unbounded if its direction
has a nonzero evaluation. -/
lemma not_isBounded_range_add_smul_of_eval_ne_zero
    {g v : StrongDual ℝ E} {z : E} (hz : v z ≠ 0) :
    ¬ IsBounded (Set.range fun β : ℝ => g + β • v) := by
  -- Evaluate the affine line at the witness point; boundedness would descend to a real affine
  -- line with nonzero slope.
  intro hbounded
  have himage :
      IsBounded ((fun h : StrongDual ℝ E ↦ h z) '' Set.range (fun β : ℝ => g + β • v)) :=
    (ContinuousLinearMap.lipschitzWith_apply z).isBounded_image hbounded
  have himage_eq :
      (fun h : StrongDual ℝ E ↦ h z) '' Set.range (fun β : ℝ => g + β • v) =
        Set.range (fun β : ℝ => g z + β * v z) := by
    ext t
    constructor
    · rintro ⟨h, ⟨β, rfl⟩, rfl⟩
      refine ⟨β, ?_⟩
      simp [smul_eq_mul]
    · rintro ⟨β, rfl⟩
      refine ⟨g + β • v, ⟨β, rfl⟩, ?_⟩
      simp [smul_eq_mul]
  rw [himage_eq] at himage
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp himage
  have hR_nonneg : 0 ≤ R := by
    have hmem : g z ∈ Metric.closedBall (0 : ℝ) R := hR ⟨0, by simp⟩
    have hnorm : ‖g z‖ ≤ R := by
      simpa [Metric.closedBall, dist_eq_norm] using hmem
    exact le_trans (norm_nonneg (g z)) hnorm
  let β : ℝ := (R + |g z| + 1) / v z
  have hβmul : β * v z = R + |g z| + 1 := by
    dsimp [β]
    field_simp [hz]
  have hmem : g z + β * v z ∈ Metric.closedBall (0 : ℝ) R := hR ⟨β, rfl⟩
  have hnorm : ‖g z + β * v z‖ ≤ R := by
    simpa [Metric.closedBall, dist_eq_norm] using hmem
  have hnonneg : 0 ≤ g z + (R + |g z| + 1) := by
    nlinarith [neg_abs_le (g z), hR_nonneg]
  have hgt : R < g z + (R + |g z| + 1) := by
    nlinarith [neg_abs_le (g z)]
  rw [hβmul, Real.norm_eq_abs, abs_of_nonneg hnonneg] at hnorm
  linarith

/-- A continuous real-linear functional with norm greater than one has an evaluation
strictly greater than the norm of its argument. -/
lemma exists_eval_sub_norm_pos_of_one_lt_norm
    {y : StrongDual ℝ E} (hy : 1 < ‖y‖) :
    ∃ x : E, 0 < y x - ‖x‖ := by
  -- Choose a point where the functional grows faster than the unit slope `‖x‖`.
  rcases y.exists_mul_lt_of_lt_opNorm (zero_le_one : 0 ≤ (1 : ℝ)) hy with ⟨x, hx⟩
  have hx' : ‖x‖ < ‖y x‖ := by simpa using hx
  by_cases hsign : 0 ≤ y x
  · -- In the nonnegative case, `|y x| = y x`, so the gap is already positive.
    refine ⟨x, ?_⟩
    calc
      0 < ‖y x‖ - ‖x‖ := sub_pos.mpr hx'
      _ = y x - ‖x‖ := by rw [Real.norm_of_nonneg hsign]
  · -- Otherwise replace `x` by `-x` so that the evaluation becomes positive.
    refine ⟨-x, ?_⟩
    have hneg : y x < 0 := lt_of_not_ge hsign
    calc
      0 < ‖y x‖ - ‖x‖ := sub_pos.mpr hx'
      _ = (-y x) - ‖x‖ := by rw [Real.norm_eq_abs, abs_of_neg hneg]
      _ = y (-x) - ‖-x‖ := by simp

open Metric

/-- The operator norm of a continuous real-linear functional is the supremum of its signed
evaluations on the closed unit ball. -/
theorem ContinuousLinearMap.norm_eq_sSup_eval_closedUnitBall (s : StrongDual ℝ E) :
    ‖s‖ = sSup (s '' closedBall (0 : E) 1) := by
  let S : Set ℝ := s '' closedBall (0 : E) 1
  let T : Set ℝ := (fun x : E ↦ ‖s x‖) '' closedBall (0 : E) 1
  have hS_nonempty : S.Nonempty := ⟨0, ⟨0, by simp, by simp⟩⟩
  have hS_bound : ∀ y ∈ S, y ≤ ‖s‖ := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    calc
      s x ≤ |s x| := le_abs_self _
      _ ≤ ‖s‖ := by simpa only [Real.norm_eq_abs] using s.unit_le_opNorm x hx_norm
  have hS_bdd : BddAbove S := ⟨‖s‖, hS_bound⟩
  have hT_nonempty : T.Nonempty := ⟨0, ⟨0, by simp, by simp⟩⟩
  have hT_subset : T ⊆ S := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    by_cases hsx : 0 ≤ s x
    · refine ⟨x, hx, ?_⟩
      change s x = ‖s x‖
      rw [Real.norm_eq_abs, abs_of_nonneg hsx]
    · have hnegx : -x ∈ closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff, norm_neg]
        exact mem_closedBall_zero_iff.mp hx
      refine ⟨-x, hnegx, ?_⟩
      change s (-x) = ‖s x‖
      rw [map_neg, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hsx)]
  have hsSup_T_le : sSup T ≤ sSup S := by
    refine csSup_le hT_nonempty ?_
    intro y hy
    exact le_csSup hS_bdd (hT_subset hy)
  have hT_eq : sSup T = ‖s‖ := ContinuousLinearMap.sSup_unitClosedBall_eq_norm s
  exact le_antisymm (hT_eq.symm.trans_le hsSup_T_le) (csSup_le hS_nonempty hS_bound)

/-- On a finite-dimensional real normed space, the operator norm of a continuous real-linear
functional is attained as a signed evaluation at some vector in the closed unit ball. -/
theorem ContinuousLinearMap.exists_norm_eq_apply_on_closedUnitBall [FiniteDimensional ℝ E]
    (g : StrongDual ℝ E) : ∃ x ∈ closedBall (0 : E) 1, ‖g‖ = g x := by
  -- Compactness of the closed unit ball and continuity of evaluation give a maximizer.
  have hcompact : IsCompact (closedBall (0 : E) 1) := isCompact_closedBall (0 : E) 1
  -- The closed unit ball is nonempty, with witness `0`.
  have hzero_mem : (0 : E) ∈ closedBall (0 : E) 1 := by
    simp
  have hnonempty : Set.Nonempty (closedBall (0 : E) 1) := ⟨0, hzero_mem⟩
  have hcont : ContinuousOn (fun x : E ↦ g x) (closedBall (0 : E) 1) :=
    g.continuous.continuousOn
  -- A continuous real-valued function on a compact nonempty set attains its supremum.
  obtain ⟨x, hx, hsSup⟩ := hcompact.exists_sSup_image_eq hnonempty hcont
  refine ⟨x, hx, ?_⟩
  -- Identify the attained supremum with the operator norm.
  calc
    ‖g‖ = sSup (g '' closedBall (0 : E) 1) :=
      ContinuousLinearMap.norm_eq_sSup_eval_closedUnitBall g
    _ = g x := hsSup

/-- The primal counterparts of a continuous real-linear functional are the vectors in the closed
unit ball where its evaluation equals its operator norm. -/
def primalCounterparts (a : E →L[ℝ] ℝ) : Set E :=
  { x : E | ‖x‖ ≤ 1 ∧ a x = ‖a‖ }

/-- A maximizer of a continuous real-linear functional on the closed unit ball bounds the norm
of every evaluation on that ball. -/
lemma norm_apply_le_of_isMaxOn_closedBall
    {a : E →L[ℝ] ℝ} {x0 x : E}
    (_hx0 : x0 ∈ closedBall (0 : E) 1)
    (hmax : IsMaxOn a (closedBall (0 : E) 1) x0)
    (hx : x ∈ closedBall (0 : E) 1) :
    ‖a x‖ ≤ a x0 := by
  rw [isMaxOn_iff] at hmax
  have hnegx : -x ∈ closedBall (0 : E) 1 := by
    -- The closed unit ball is symmetric, so `-x` stays admissible.
    rw [mem_closedBall_zero_iff] at hx ⊢
    simpa [norm_neg] using hx
  have hx_le : a x ≤ a x0 :=
    hmax x hx
  have hnegx_le : -a x ≤ a x0 := by
    -- Evaluating at `-x` converts the maximizing inequality into the opposite-sign bound.
    simpa using hmax (-x) hnegx
  have hleft : -a x0 ≤ a x := by
    linarith
  have habs_le : |a x| ≤ a x0 :=
    abs_le.mpr ⟨hleft, hx_le⟩
  simpa [Real.norm_eq_abs] using habs_le

/-- The operator norm of a continuous real-linear functional is at most its evaluation at any
maximizer on the closed unit ball. -/
lemma norm_le_apply_of_isMaxOn_closedBall
    {a : E →L[ℝ] ℝ} {x0 : E}
    (hx0 : x0 ∈ closedBall (0 : E) 1)
    (hmax : IsMaxOn a (closedBall (0 : E) 1) x0) :
    ‖a‖ ≤ a x0 := by
  rw [isMaxOn_iff] at hmax
  have hzero_mem : (0 : E) ∈ closedBall (0 : E) 1 := by
    -- The origin is in the closed unit ball, so maximality makes `a x0` nonnegative.
    simp
  have hx0_nonneg : 0 ≤ a x0 := by
    simpa using hmax 0 hzero_mem
  have hbound : ∀ x : E, ‖a x‖ ≤ a x0 * ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · -- The zero vector contributes the trivial bound.
      subst hx
      simp
    · have hnormx_ne : ‖x‖ ≠ 0 :=
        norm_ne_zero_iff.mpr hx
      let y : E := ‖x‖⁻¹ • x
      have hy_norm : ‖y‖ = 1 := by
        -- The normalized vector lies on the unit sphere.
        dsimp [y]
        calc
          ‖‖x‖⁻¹ • x‖ = ‖‖x‖⁻¹‖ * ‖x‖ := norm_smul _ _
          _ = ‖x‖⁻¹ * ‖x‖ := by
            rw [Real.norm_eq_abs, abs_of_nonneg]
            positivity
          _ = 1 := by
            rw [inv_mul_cancel₀ hnormx_ne]
      have hy_mem : y ∈ closedBall (0 : E) 1 := by
        -- Normalize `x` onto the unit sphere to use maximality on the unit ball.
        rw [mem_closedBall_zero_iff]
        exact hy_norm.le
      have hy_bound : ‖a y‖ ≤ a x0 :=
        norm_apply_le_of_isMaxOn_closedBall hx0 (isMaxOn_iff.mpr hmax) hy_mem
      have hx_eq : x = ‖x‖ • y := by
        -- Undo the normalization so the global operator-norm bound can be recovered.
        dsimp [y]
        rw [smul_smul, mul_inv_cancel₀ hnormx_ne, one_smul]
      calc
        ‖a x‖ = ‖a (‖x‖ • y)‖ := by
          exact congrArg (fun z ↦ ‖a z‖) hx_eq
        _ = ‖‖x‖ • a y‖ := by
          rw [map_smul]
        _ = ‖‖x‖‖ * ‖a y‖ := norm_smul _ _
        _ = ‖x‖ * ‖a y‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg]
          exact norm_nonneg _
        _ ≤ ‖x‖ * a x0 := by
          exact mul_le_mul_of_nonneg_left hy_bound (norm_nonneg _)
        _ = a x0 * ‖x‖ := by
          rw [mul_comm]
  exact a.opNorm_le_bound hx0_nonneg hbound

/-- A vector is a primal counterpart of a continuous real-linear functional if and only if it
belongs to the closed unit ball and maximizes the functional on that ball. -/
theorem mem_Λ_iff
    {a : E →L[ℝ] ℝ} {aDagger : E} :
    aDagger ∈ primalCounterparts a ↔
      aDagger ∈ closedBall (0 : E) 1 ∧ IsMaxOn a (closedBall (0 : E) 1) aDagger := by
  constructor
  · intro haDagger
    rcases haDagger with ⟨haDagger_norm, haDagger_eq⟩
    constructor
    · -- Rewrite the defining norm bound as closed-ball membership.
      rwa [mem_closedBall_zero_iff]
    · -- The defining norm attainment forces `aDagger` to maximize `a` on the closed unit ball.
      rw [isMaxOn_iff]
      intro x hx
      have hx_norm : ‖x‖ ≤ 1 := by
        rwa [mem_closedBall_zero_iff] at hx
      calc
        a x ≤ ‖a x‖ := le_abs_self _
        _ ≤ ‖a‖ := by
          simpa [Real.norm_eq_abs] using a.unit_le_opNorm x hx_norm
        _ = a aDagger := haDagger_eq.symm
  · rintro ⟨haDagger_ball, hmax⟩
    have haDagger_norm : ‖aDagger‖ ≤ 1 := by
      rwa [mem_closedBall_zero_iff] at haDagger_ball
    have hupper : a aDagger ≤ ‖a‖ := by
      -- The unit-ball bound gives the easy inequality `a aDagger ≤ ‖a‖`.
      have hnorm : ‖a aDagger‖ ≤ ‖a‖ :=
        a.unit_le_opNorm aDagger haDagger_norm
      exact (le_abs_self (a aDagger)).trans <| by
        simpa [Real.norm_eq_abs] using hnorm
    have hlower : ‖a‖ ≤ a aDagger :=
      norm_le_apply_of_isMaxOn_closedBall haDagger_ball hmax
    -- Combine the norm bound and maximality lower bound to recover the defining equality.
    constructor
    · exact haDagger_norm
    · exact le_antisymm hupper hlower

/-- Every primal counterpart of a nonzero continuous real-linear functional has norm one. -/
theorem norm_eq_one_of_mem_primalCounterparts
    {a : E →L[ℝ] ℝ} (ha : a ≠ 0) {aDagger : E}
    (haDagger : aDagger ∈ primalCounterparts a) :
    ‖aDagger‖ = 1 := by
  rcases haDagger with ⟨haDagger_norm, haDagger_eq⟩
  have hnorma_pos : 0 < ‖a‖ :=
    norm_pos_iff.mpr ha
  have hnorma_le : ‖a‖ ≤ ‖a‖ * ‖aDagger‖ := by
    -- Rewrite the norm-attainment equation into an operator-norm lower bound.
    calc
      ‖a‖ = ‖a aDagger‖ := by
        rw [haDagger_eq, Real.norm_eq_abs, abs_of_nonneg]
        exact norm_nonneg _
      _ ≤ ‖a‖ * ‖aDagger‖ := a.le_opNorm aDagger
  have hone_le : 1 ≤ ‖aDagger‖ := by
    -- Strictly shrinking `aDagger` would contradict the attained operator norm.
    by_contra hone_le
    have hlt : ‖aDagger‖ < 1 :=
      lt_of_not_ge hone_le
    have hmul_lt : ‖a‖ * ‖aDagger‖ < ‖a‖ := by
      simpa [mul_one] using mul_lt_mul_of_pos_left hlt hnorma_pos
    exact not_lt_of_ge hnorma_le hmul_lt
  exact le_antisymm haDagger_norm hone_le

/-- The primal counterparts of the zero continuous real-linear functional form the closed unit ball. -/
theorem primalCounterparts_eq_closedBall_of_eq_zero
    {a : E →L[ℝ] ℝ} (ha : a = 0) :
    primalCounterparts a = closedBall (0 : E) 1 := by
  ext x
  constructor
  · intro hx
    -- When `a = 0`, the owner condition keeps only the closed-ball bound.
    rw [mem_closedBall_zero_iff]
    rw [ha] at hx
    exact hx.1
  · intro hx
    -- Conversely, every point of the closed unit ball satisfies the trivial zero-functional clause.
    rw [primalCounterparts, ha]
    constructor
    · simpa [mem_closedBall_zero_iff] using hx
    · simp

/-- A continuous real-linear functional evaluates to its operator norm at every primal counterpart. -/
theorem apply_eq_norm_of_mem_primalCounterparts
    {a : E →L[ℝ] ℝ} {aDagger : E}
    (haDagger : aDagger ∈ primalCounterparts a) :
    a aDagger = ‖a‖ := by
  -- Unfold the owner definition and read off the norm-attainment equality.
  exact haDagger.2

section

open Filter
open scoped Topology

/-- Convergent sequences of continuous real-linear functionals and base points give a
convergent extended-real-valued pairing with the difference from a fixed point. -/
lemma tendsto_subgradient_pairing_ereal
    (a : ℕ → StrongDual ℝ E) (b : ℕ → E) {aBar : StrongDual ℝ E} {bBar z : E}
    (ha : Tendsto a atTop (𝓝 aBar)) (hb : Tendsto b atTop (𝓝 bBar)) :
    Tendsto (fun k ↦ (((a k) (z - b k) : ℝ) : EReal)) atTop
      (𝓝 (((aBar (z - bBar) : ℝ) : EReal))) := by
  -- First pass to the real pairing by joint continuity of evaluation.
  have hdiff : Tendsto (fun k ↦ z - b k) atTop (𝓝 (z - bBar)) := tendsto_const_nhds.sub hb
  have hpair_real : Tendsto (fun k ↦ (a k) (z - b k)) atTop (𝓝 (aBar (z - bBar))) := by
    have hcont : Continuous (fun p : StrongDual ℝ E × E ↦ p.1 p.2) := by
      exact continuous_fst.clm_apply continuous_snd
    have hprod : Tendsto (fun k ↦ (a k, z - b k)) atTop (𝓝 (aBar, z - bBar)) := by
      exact ha.prodMk_nhds hdiff
    exact (hcont.tendsto (aBar, z - bBar)).comp hprod
  -- Then transport the real limit through the continuous coercion `ℝ → EReal`.
  exact (continuous_coe_real_ereal.tendsto _).comp hpair_real

end

section

open scoped NNReal

universe v

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- If the operator norm of a continuous real-linear functional exceeds a nonnegative
threshold `L`, some unit vector has signed evaluation strictly greater than `L`. -/
lemma StrongDual.exists_unit_apply_gt_of_lt_norm {s : StrongDual ℝ E₂} {L : NNReal}
    (hLt : (L : ℝ) < ‖s‖) :
    ∃ u : E₂, ‖u‖ = 1 ∧ (L : ℝ) < s u := by
  have hLt' : L < ‖s‖₊ := by
    exact_mod_cast hLt
  obtain ⟨u, hu, hsu⟩ :=
      ContinuousLinearMap.exists_nnnorm_eq_one_lt_apply_of_lt_opNNNorm s hLt'
  have hu_real : ‖u‖ = 1 := by
    simpa using congrArg NNReal.toReal hu
  have hsu_real : (L : ℝ) < ‖s u‖ := by
    exact_mod_cast hsu
  -- Normalize the sign so the witness has positive evaluation rather than merely large absolute
  -- value.
  by_cases hnonneg : 0 ≤ s u
  · refine ⟨u, hu_real, ?_⟩
    simpa [Real.norm_of_nonneg hnonneg] using hsu_real
  · have hneg : s u < 0 := lt_of_not_ge hnonneg
    refine ⟨-u, by simpa [norm_neg] using hu_real, ?_⟩
    have hneg_eval : (L : ℝ) < -s u := by
      simpa [Real.norm_of_nonpos hneg.le] using hsu_real
    simpa using hneg_eval

/-- On a nontrivial real normed space, every strict lower bound on the norm of a continuous
linear functional is exceeded by a signed evaluation on the unit sphere. -/
lemma StrongDual.exists_gt_eval_on_unitSphere [Nontrivial E₂] (s : StrongDual ℝ E₂) {b : ℝ}
    (hb : b < ‖s‖) :
    ∃ u : E₂, u ∈ sphere (0 : E₂) 1 ∧ b < s u := by
  by_cases hs0 : ‖s‖ = 0
  · obtain ⟨u, hu⟩ :=
      (NormedSpace.sphere_nonempty (x := (0 : E₂)) (r := (1 : ℝ))).mpr zero_le_one
    have hs_zero : s = 0 := (ContinuousLinearMap.opNorm_zero_iff s).mp hs0
    refine ⟨u, hu, ?_⟩
    simpa [hs_zero] using hb
  · have hnorm_pos : 0 < ‖s‖ := lt_of_le_of_ne (norm_nonneg s) fun h ↦ hs0 h.symm
    let r : NNReal := ⟨max b 0, le_max_right _ _⟩
    have hr_lt : (r : ℝ) < ‖s‖ := by
      dsimp [r]
      exact max_lt_iff.mpr ⟨hb, hnorm_pos⟩
    have hr_lt' : r < ‖s‖₊ := by
      exact_mod_cast hr_lt
    obtain ⟨u, hu, hsu⟩ := s.exists_nnnorm_eq_one_lt_apply_of_lt_opNNNorm hr_lt'
    have hu_norm : ‖u‖ = 1 := by
      simpa using congrArg NNReal.toReal hu
    have hu_sphere : u ∈ sphere (0 : E₂) 1 := mem_sphere_zero_iff_norm.mpr hu_norm
    have hsu_real : (r : ℝ) < ‖s u‖ := by
      exact_mod_cast hsu
    -- Normalize the sign to remove the absolute value from the sphere witness.
    by_cases hnonneg : 0 ≤ s u
    · refine ⟨u, hu_sphere, ?_⟩
      calc
        b ≤ r := le_max_left _ _
        _ < ‖s u‖ := hsu_real
        _ = s u := by rw [Real.norm_of_nonneg hnonneg]
    · have hneg : s u < 0 := lt_of_not_ge hnonneg
      refine ⟨-u, by simpa [mem_sphere_zero_iff_norm, norm_neg] using hu_sphere, ?_⟩
      calc
        b ≤ r := le_max_left _ _
        _ < ‖s u‖ := hsu_real
        _ = -s u := by rw [Real.norm_of_nonpos hneg.le]
        _ = s (-u) := by simp

/-- The norm of a continuous real-linear functional equals the supremum of its signed
evaluations on the unit sphere. In a trivial space both sides are zero. -/
lemma StrongDual.norm_eq_sSup_eval_unitSphere (s : StrongDual ℝ E₂) :
    ‖s‖ = sSup (s '' sphere (0 : E₂) 1) := by
  classical
  cases subsingleton_or_nontrivial E₂
  · -- In the degenerate branch, the unit sphere is empty and every functional is zero.
    simp [sphere_eq_empty_of_subsingleton one_ne_zero]
  · let S : Set ℝ := s '' sphere (0 : E₂) 1
    have hS_nonempty : S.Nonempty := by
      obtain ⟨u, hu⟩ :=
        (NormedSpace.sphere_nonempty (x := (0 : E₂)) (r := (1 : ℝ))).mpr zero_le_one
      exact ⟨s u, ⟨u, hu, rfl⟩⟩
    have hS_le : ∀ y ∈ S, y ≤ ‖s‖ := by
      intro y hy
      rcases hy with ⟨u, hu, rfl⟩
      have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
      -- Every sphere evaluation is bounded by the functional norm.
      calc
        s u ≤ |s u| := le_abs_self _
        _ = ‖s u‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖s‖ * ‖u‖ := s.le_opNorm u
        _ = ‖s‖ := by rw [hu_norm, mul_one]
    have hS_eq : sSup S = ‖s‖ := by
      refine csSup_eq_of_forall_le_of_forall_lt_exists_gt hS_nonempty hS_le ?_
      intro b hb
      obtain ⟨u, hu, hbu⟩ := StrongDual.exists_gt_eval_on_unitSphere s hb
      exact ⟨s u, ⟨u, hu, rfl⟩, hbu⟩
    simpa [S] using hS_eq.symm

/-- The signed evaluations of a continuous dual-valued linear map on the product of the two
unit spheres are bounded above by its operator norm. -/
lemma ContinuousLinearMap.bddAbove_dualPairing_unitSpheres (A : E₁ →L[ℝ] StrongDual ℝ E₂) :
    BddAbove ((fun xu : E₁ × E₂ ↦ A xu.1 xu.2) ''
      Set.prod (sphere (0 : E₁) 1) (sphere (0 : E₂) 1)) := by
  refine ⟨‖A‖, ?_⟩
  intro r hr
  rcases hr with ⟨⟨x, u⟩, hxu, rfl⟩
  rcases hxu with ⟨hx, hu⟩
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
  -- First bound the target-side evaluation by the norm of the slice `A x`.
  calc
    A x u ≤ |A x u| := le_abs_self _
    _ = ‖A x u‖ := by rw [Real.norm_eq_abs]
    _ ≤ ‖A x‖ * ‖u‖ := (A x).le_opNorm u
    _ = ‖A x‖ := by rw [hu_norm, mul_one]
    _ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
    _ = ‖A‖ := by rw [hx_norm, mul_one]

/-- The operator norm of a continuous linear map into a real continuous dual equals the
supremum of its signed pairings over the product of the two unit spheres. If either
space is trivial, the pairing image is empty and both sides are zero. -/
theorem ContinuousLinearMap.norm_eq_sSup_dualPairing_unitSpheres (A : E₁ →L[ℝ] StrongDual ℝ E₂) :
    ‖A‖ =
      sSup ((fun xu : E₁ × E₂ ↦ A xu.1 xu.2) ''
        Set.prod (sphere (0 : E₁) 1) (sphere (0 : E₂) 1)) := by
  classical
  cases subsingleton_or_nontrivial E₁
  · have hsphere : sphere (0 : E₁) 1 = (∅ : Set E₁) := sphere_eq_empty_of_subsingleton one_ne_zero
    have hA : A = 0 := by
      ext x
      have hx : x = 0 := Subsingleton.elim _ _
      subst hx
      simp
    -- In the degenerate source branch, both the norm and the product image collapse to zero.
    subst hA
    rw [hsphere]
    have himage :
        ((fun xu : E₁ × E₂ ↦ (0 : E₁ →L[ℝ] StrongDual ℝ E₂) xu.1 xu.2) ''
          (∅ : Set E₁).prod (sphere (0 : E₂) 1)) = (∅ : Set ℝ) := by
      have hprod : (∅ : Set E₁).prod (sphere (0 : E₂) 1) = (∅ : Set (E₁ × E₂)) := by
        ext xu
        constructor
        · intro h
          exact h.1
        · intro h
          cases h
      rw [hprod]
      simp
    rw [himage]
    rw [Real.sSup_empty]
    exact ContinuousLinearMap.opNorm_zero
  · cases subsingleton_or_nontrivial E₂
    · have hsphere : sphere (0 : E₂) 1 = (∅ : Set E₂) := sphere_eq_empty_of_subsingleton one_ne_zero
      have hA : A = 0 := by
        ext x u
        have hu : u = 0 := Subsingleton.elim _ _
        subst hu
        simp
      -- In the degenerate target branch, every dual value is zero and the target sphere is empty.
      subst hA
      rw [hsphere]
      have himage :
          ((fun xu : E₁ × E₂ ↦ (0 : E₁ →L[ℝ] StrongDual ℝ E₂) xu.1 xu.2) ''
            (sphere (0 : E₁) 1).prod (∅ : Set E₂)) = (∅ : Set ℝ) := by
        have hprod : (sphere (0 : E₁) 1).prod (∅ : Set E₂) = (∅ : Set (E₁ × E₂)) := by
          ext xu
          constructor
          · intro h
            exact h.2
          · intro h
            cases h
        rw [hprod]
        simp
      rw [himage]
      rw [Real.sSup_empty]
      exact ContinuousLinearMap.opNorm_zero
    · let S : Set ℝ := ((fun xu : E₁ × E₂ ↦ A xu.1 xu.2) ''
        Set.prod (sphere (0 : E₁) 1) (sphere (0 : E₂) 1))
      have hS_nonempty : S.Nonempty := by
        obtain ⟨x, hx⟩ :=
          (NormedSpace.sphere_nonempty (x := (0 : E₁)) (r := (1 : ℝ))).mpr zero_le_one
        obtain ⟨u, hu⟩ :=
          (NormedSpace.sphere_nonempty (x := (0 : E₂)) (r := (1 : ℝ))).mpr zero_le_one
        exact ⟨A x u, ⟨(x, u), ⟨hx, hu⟩, rfl⟩⟩
      have hS_le : ∀ y ∈ S, y ≤ ‖A‖ := by
        intro y hy
        rcases hy with ⟨⟨x, u⟩, hxu, rfl⟩
        rcases hxu with ⟨hx, hu⟩
        have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
        -- Bound each product-sphere value by the operator norm of `A`.
        calc
          A x u ≤ |A x u| := le_abs_self _
          _ = ‖A x u‖ := by rw [Real.norm_eq_abs]
          _ ≤ ‖A x‖ * ‖u‖ := (A x).le_opNorm u
          _ = ‖A x‖ := by rw [hu_norm, mul_one]
          _ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
          _ = ‖A‖ := by rw [hx_norm, mul_one]
      have hS_eq : sSup S = ‖A‖ := by
        refine csSup_eq_of_forall_le_of_forall_lt_exists_gt hS_nonempty hS_le ?_
        intro b hb
        by_cases hA0 : ‖A‖ = 0
        · obtain ⟨x, hx⟩ :=
            (NormedSpace.sphere_nonempty (x := (0 : E₁)) (r := (1 : ℝ))).mpr zero_le_one
          obtain ⟨u, hu⟩ :=
            (NormedSpace.sphere_nonempty (x := (0 : E₂)) (r := (1 : ℝ))).mpr zero_le_one
          have hA_zero : A = 0 := (ContinuousLinearMap.opNorm_zero_iff A).mp hA0
          refine ⟨0, ⟨(x, u), ⟨hx, hu⟩, by simp [hA_zero]⟩, ?_⟩
          simpa [hA0] using hb
        · have hnorm_pos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) fun h ↦ hA0 h.symm
          let r : NNReal := ⟨max b 0, le_max_right _ _⟩
          have hr_lt : (r : ℝ) < ‖A‖ := by
            dsimp [r]
            exact max_lt_iff.mpr ⟨hb, hnorm_pos⟩
          have hr_lt' : r < ‖A‖₊ := by
            exact_mod_cast hr_lt
          obtain ⟨x, hx_nnnorm, hrx⟩ := A.exists_nnnorm_eq_one_lt_apply_of_lt_opNNNorm hr_lt'
          have hx_norm : ‖x‖ = 1 := by
            simpa using congrArg NNReal.toReal hx_nnnorm
          have hx_sphere : x ∈ sphere (0 : E₁) 1 := mem_sphere_zero_iff_norm.mpr hx_norm
          have hrx_real : (r : ℝ) < ‖A x‖ := by
            exact_mod_cast hrx
          -- Use the target-side sphere witness to turn the slice norm gap into a product witness.
          obtain ⟨u, hu, hxu⟩ := StrongDual.exists_gt_eval_on_unitSphere (A x) hrx_real
          exact ⟨A x u, ⟨(x, u), ⟨hx_sphere, hu⟩, rfl⟩, lt_of_le_of_lt (le_max_left _ _) hxu⟩
      simpa [S] using hS_eq.symm

end

/-- A continuous linear functional on `E × ℝ` evaluates as `l (x, μ) = l (x, 0) + μ * l (0, 1)`. -/
lemma strongDual_apply_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : StrongDual ℝ (E × ℝ)) (x : E) (μ : ℝ) :
    l (x, μ) = l (x, (0 : ℝ)) + μ * l ((0 : E), (1 : ℝ)) := by
  have hdecomp : (x, μ) = (x, (0 : ℝ)) + ((0 : E), μ) := by
    ext <;> simp
  have hsmul : ((0 : E), μ) = μ • ((0 : E), (1 : ℝ)) := by
    ext <;> simp
  have hl0 : l ((0 : E), μ) = μ * l ((0 : E), (1 : ℝ)) := by
    calc
      l ((0 : E), μ) = l (μ • ((0 : E), (1 : ℝ))) := congrArg l hsmul
      _ = μ • l ((0 : E), (1 : ℝ)) := l.map_smul μ ((0 : E), (1 : ℝ))
      _ = μ * l ((0 : E), (1 : ℝ)) := by simp [smul_eq_mul]
  calc
    l (x, μ) = l ((x, (0 : ℝ)) + ((0 : E), μ)) := congrArg l hdecomp
    _ = l (x, (0 : ℝ)) + l ((0 : E), μ) := l.map_add (x, (0 : ℝ)) ((0 : E), μ)
    _ = l (x, (0 : ℝ)) + μ * l ((0 : E), (1 : ℝ)) := by simp [hl0]
