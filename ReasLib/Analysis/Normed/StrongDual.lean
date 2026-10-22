module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Filter.Extr
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Tactic.Positivity

@[expose] public section

universe u

open Bornology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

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
    (ContinuousLinearMap.lipschitz_apply z).isBounded_image hbounded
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
