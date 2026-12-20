/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import ReasLib.Data.EReal.Function
public import ReasLib.Optimization.Proximal.Norm
public import Mathlib.Geometry.Convex.Cone.Basic
public import ReasLib.Analysis.Convex.WithTopFunction
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Lorentz cone as a norm epigraph

The second-order cone consists of pairs `(x, t)` with `‖x‖ ≤ t`, and its
interior is given by the strict inequality. The norm epigraph is convex
and stable under addition and positive scaling. In a real inner product
space the Lorentz discriminant for an interior point and any direction
is nonnegative.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 6.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 5.
-/

public section

noncomputable section

universe u

namespace LorentzCone

variable {E : Type u} [NormedAddCommGroup E]

/-- A pair `(x, t)` belongs to the Lorentz cone, the real epigraph of the unit norm
penalty, exactly when `‖x‖ ≤ t`. -/
@[simp] theorem mem_iff (x : E) (t : ℝ) :
    (x, t) ∈ realEpigraph (norm_penalty 1) ↔ ‖x‖ ≤ t := by
  simp [realEpigraph, norm_penalty]

section

variable [InnerProductSpace ℝ E]

/-- The Lorentz cone is convex, since it is the epigraph of the convex norm function. -/
lemma convex :
    Convex ℝ (realEpigraph (norm_penalty 1 : E → EReal)) := by
  -- Rewrite to the ordinary real-valued epigraph of the norm, where convexity is standard.
  have hnorm : ConvexOn ℝ Set.univ (fun y : E ↦ ‖y‖) :=
    convexOn_norm convex_univ
  have hepigraph : Convex ℝ {p : E × ℝ | p.1 ∈ Set.univ ∧ ‖p.1‖ ≤ p.2} :=
    hnorm.convex_epigraph
  simpa [realEpigraph, norm_penalty] using hepigraph

end

open Set Filter
open scoped Topology

section

variable [NormedSpace ℝ E]

/-- Multiplication by a positive scalar preserves the Lorentz cone inequality. -/
theorem secondOrderCone_smul_mem {τ : ℝ} (hτ : 0 < τ) {p : E × ℝ}
    (hp : ‖p.1‖ ≤ p.2) :
    ‖(τ • p).1‖ ≤ (τ • p).2 := by
  calc
    ‖(τ • p).1‖ = τ * ‖p.1‖ := by
      simp [norm_smul, Real.norm_of_nonneg hτ.le]
    _ ≤ τ * p.2 := mul_le_mul_of_nonneg_left hp hτ.le
    _ = (τ • p).2 := by rfl

end

/-- The second-order cone is closed under vector addition. -/
theorem secondOrderCone_add_mem {p q : E × ℝ}
    (hp : ‖p.1‖ ≤ p.2) (hq : ‖q.1‖ ≤ q.2) :
    ‖(p + q).1‖ ≤ (p + q).2 := by
  calc
    ‖(p + q).1‖ ≤ ‖p.1‖ + ‖q.1‖ := norm_add_le _ _
    _ ≤ p.2 + q.2 := add_le_add hp hq
    _ = (p + q).2 := rfl

/-- The second-order cone `K₂ = {(x, t) | ‖x‖ ≤ t}` in `E × ℝ`. -/
@[expose] def secondOrderCone (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexCone ℝ (E × ℝ) where
  carrier := constrainedEpigraph (Set.univ : Set E) fun x ↦ ((‖x‖ : ℝ) : WithTop ℝ)
  smul_mem' := fun {_c} hc {_x} hx ↦ by
    simpa [constrainedEpigraph] using
      secondOrderCone_smul_mem hc (by simpa [constrainedEpigraph] using hx)
  add_mem' := fun {_x} hx {_y} hy ↦ by
    simpa [constrainedEpigraph] using
      secondOrderCone_add_mem
        (by simpa [constrainedEpigraph] using hx)
        (by simpa [constrainedEpigraph] using hy)

section

variable [NormedSpace ℝ E]

-- Unfolding the constrained epigraph gives the norm inequality.
/-- Membership in `secondOrderCone` means that the scalar coordinate dominates the norm
of the vector coordinate. -/
@[simp]
theorem mem_secondOrderCone_iff (p : E × ℝ) :
    p ∈ (secondOrderCone E : Set (E × ℝ)) ↔ ‖p.1‖ ≤ p.2 := by
  change p ∈ constrainedEpigraph (Set.univ : Set E) (fun x ↦ ((‖x‖ : ℝ) : WithTop ℝ)) ↔
      ‖p.1‖ ≤ p.2
  simp [constrainedEpigraph]

-- Proof sketch: `secondOrderCone` is the closed sublevel set of the continuous function
-- `p ↦ ‖p.1‖ - p.2`, so its interior is obtained by replacing the weak inequality by the strict
-- inequality `‖p.1‖ < p.2`.
/-- A point lies in the interior of `secondOrderCone` exactly when its scalar coordinate is
strictly larger than the norm of its vector coordinate. -/
theorem mem_interior_secondOrderCone_iff (p : E × ℝ) :
    p ∈ interior (secondOrderCone E : Set (E × ℝ)) ↔ ‖p.1‖ < p.2 := by
  constructor
  · intro hp
    have hpK : p ∈ (secondOrderCone E : Set (E × ℝ)) := interior_subset hp
    have hp_le : ‖p.1‖ ≤ p.2 := (mem_secondOrderCone_iff p).1 hpK
    -- Exclude the boundary case by perturbing only the scalar coordinate downward.
    by_contra hp_not_strict
    have hp_eq : ‖p.1‖ = p.2 := le_antisymm hp_le (not_lt.mp hp_not_strict)
    let γ : ℝ → E × ℝ := fun s ↦ (p.1, s)
    have hγ : Continuous γ := by
      fun_prop
    have hpre : γ ⁻¹' interior (secondOrderCone E : Set (E × ℝ)) ∈ nhds p.2 := by
      exact hγ.continuousAt.preimage_mem_nhds
        (IsOpen.mem_nhds isOpen_interior (by simpa [γ] using hp))
    rcases Metric.mem_nhds_iff.mp hpre with ⟨ε, hε, hεsub⟩
    have hdown : p.2 - ε / 2 ∈ Metric.ball p.2 ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hneg : p.2 - ε / 2 - p.2 < 0 := by
        linarith
      rw [abs_of_neg hneg]
      linarith
    have hmem : γ (p.2 - ε / 2) ∈ interior (secondOrderCone E : Set (E × ℝ)) := hεsub hdown
    have hcone : γ (p.2 - ε / 2) ∈ (secondOrderCone E : Set (E × ℝ)) := interior_subset hmem
    have hbound : ‖p.1‖ ≤ p.2 - ε / 2 := by
      simpa [γ] using (mem_secondOrderCone_iff (γ (p.2 - ε / 2))).1 hcone
    rw [hp_eq] at hbound
    linarith
  · intro hp
    let φ : E × ℝ → ℝ := fun q ↦ ‖q.1‖ - q.2
    have hφ_cont : ContinuousAt φ p := by
      have hφ : Continuous φ := by
        dsimp [φ]
        fun_prop
      exact hφ.continuousAt
    have hφ_neg : φ p < 0 := by
      simpa [φ] using sub_neg.mpr hp
    have hnhds : (secondOrderCone E : Set (E × ℝ)) ∈ nhds p := by
      refine Filter.mem_of_superset
        (hφ_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hφ_neg)) ?_
      intro q hq
      have hq' : ‖q.1‖ - q.2 < 0 := by
        simpa [φ] using hq
      exact (mem_secondOrderCone_iff q).2 (le_of_lt (sub_neg.mp hq'))
    exact mem_interior_iff_mem_nhds.mpr hnhds

/-- Interior points of the second-order cone have positive scalar
coordinate. -/
theorem scalar_pos_of_mem_interior (p : E × ℝ)
    (hp : p ∈ interior (secondOrderCone E : Set (E × ℝ))) :
    0 < p.2 := by
  -- The strict interior inequality dominates the always nonnegative norm term.
  exact lt_of_le_of_lt (norm_nonneg _) ((mem_interior_secondOrderCone_iff p).1 hp)

/-- The Lorentz slack `t^2 - ‖x‖^2` is positive on the interior of the
second-order cone. -/
theorem slack_pos_of_mem_interior (p : E × ℝ)
    (hp : p ∈ interior (secondOrderCone E : Set (E × ℝ))) :
    0 < p.2 ^ (2 : ℕ) - ‖p.1‖ ^ (2 : ℕ) := by
  have hstrict : ‖p.1‖ < p.2 := (mem_interior_secondOrderCone_iff p).1 hp
  have hdiff : 0 < p.2 - ‖p.1‖ := sub_pos.mpr hstrict
  have hsum : 0 < p.2 + ‖p.1‖ := by
    have ht_pos : 0 < p.2 := scalar_pos_of_mem_interior p hp
    exact add_pos_of_pos_of_nonneg ht_pos (norm_nonneg _)
  -- Factor the slack as `(t - ‖x‖) * (t + ‖x‖)` and use the strict interior inequality.
  calc
    0 < (p.2 - ‖p.1‖) * (p.2 + ‖p.1‖) := mul_pos hdiff hsum
    _ = p.2 ^ (2 : ℕ) - ‖p.1‖ ^ (2 : ℕ) := by ring

end

variable [InnerProductSpace ℝ E]

/-- When the vector part vanishes, the Lorentz discriminant collapses
to the nonnegative term `t² ‖h‖²`. -/
private theorem secondOrderCone_lorentz_discriminant_zero_branch
    (p u : E × ℝ) (hp1 : p.1 = 0) :
    (p.2 * u.2 - inner ℝ p.1 u.1) ^ (2 : ℕ) -
        (p.2 ^ (2 : ℕ) - ‖p.1‖ ^ (2 : ℕ)) * (u.2 ^ (2 : ℕ) - ‖u.1‖ ^ (2 : ℕ)) =
      p.2 ^ (2 : ℕ) * ‖u.1‖ ^ (2 : ℕ) := by
  -- Setting `x = 0` removes the mixed inner-product term and leaves a single norm square.
  rw [hp1]
  simp [pow_two]
  ring_nf

/-- Away from the zero vector, the Lorentz discriminant is a sum of
squares obtained by splitting the direction into its component parallel to `p.1` and the
orthogonal remainder. -/
private theorem secondOrderCone_lorentz_discriminant_sum_of_squares
    (p u : E × ℝ) (hp1 : p.1 ≠ 0) :
    let α : ℝ := inner ℝ p.1 u.1 / ‖p.1‖ ^ (2 : ℕ)
    let v : E := u.1 - α • p.1
    (p.2 * u.2 - inner ℝ p.1 u.1) ^ (2 : ℕ) -
        (p.2 ^ (2 : ℕ) - ‖p.1‖ ^ (2 : ℕ)) * (u.2 ^ (2 : ℕ) - ‖u.1‖ ^ (2 : ℕ)) =
      ‖p.1‖ ^ (2 : ℕ) * (p.2 * α - u.2) ^ (2 : ℕ) +
        (p.2 ^ (2 : ℕ) - ‖p.1‖ ^ (2 : ℕ)) * ‖v‖ ^ (2 : ℕ) := by
  let α : ℝ := inner ℝ p.1 u.1 / ‖p.1‖ ^ (2 : ℕ)
  let v : E := u.1 - α • p.1
  have hnorm_sq_ne : ‖p.1‖ ^ (2 : ℕ) ≠ 0 := by
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hp1)
  have horth : inner ℝ p.1 v = 0 := by
    -- The remainder `v` is chosen orthogonal to `p.1` by subtracting the parallel component.
    dsimp [v, α]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hnorm_sq_ne]
    ring
  have hu_split : u.1 = α • p.1 + v := by
    -- Reconstruct the direction from its parallel and orthogonal pieces.
    dsimp [v]
    abel
  have hinner : inner ℝ p.1 u.1 = α * ‖p.1‖ ^ (2 : ℕ) := by
    -- The orthogonal remainder contributes no inner product with `p.1`.
    calc
      inner ℝ p.1 u.1 = inner ℝ p.1 (α • p.1 + v) := by rw [hu_split]
      _ = inner ℝ p.1 (α • p.1) + inner ℝ p.1 v := by rw [inner_add_right]
      _ = α * ‖p.1‖ ^ (2 : ℕ) + 0 := by rw [inner_smul_right, real_inner_self_eq_norm_sq, horth]
      _ = α * ‖p.1‖ ^ (2 : ℕ) := by ring
  have hnorm_split :
      ‖u.1‖ ^ (2 : ℕ) = α ^ (2 : ℕ) * ‖p.1‖ ^ (2 : ℕ) + ‖v‖ ^ (2 : ℕ) := by
    have horth' : inner ℝ (α • p.1) v = 0 := by
      rw [real_inner_smul_left, horth]
      ring
    calc
      ‖u.1‖ ^ (2 : ℕ) = ‖α • p.1 + v‖ ^ (2 : ℕ) := by rw [hu_split]
      _ = ‖α • p.1‖ ^ (2 : ℕ) + ‖v‖ ^ (2 : ℕ) := by
            simpa [pow_two] using
              norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (α • p.1) v horth'
      _ = (|α| * ‖p.1‖) ^ (2 : ℕ) + ‖v‖ ^ (2 : ℕ) := by
            rw [norm_smul, Real.norm_eq_abs]
      _ = α ^ (2 : ℕ) * ‖p.1‖ ^ (2 : ℕ) + ‖v‖ ^ (2 : ℕ) := by
            rw [pow_two, pow_two]
            nlinarith [sq_abs α]
  -- Isolate the parallel/orthogonal decomposition first, then the Lorentz
  -- discriminant becomes a scalar polynomial identity.
  calc
    (p.2 * u.2 - inner ℝ p.1 u.1) ^ (2 : ℕ) -
        (p.2 ^ (2 : ℕ) - ‖p.1‖ ^ (2 : ℕ)) * (u.2 ^ (2 : ℕ) - ‖u.1‖ ^ (2 : ℕ))
        =
      (p.2 * u.2 - α * ‖p.1‖ ^ (2 : ℕ)) ^ (2 : ℕ) -
        (p.2 ^ (2 : ℕ) - ‖p.1‖ ^ (2 : ℕ)) *
          (u.2 ^ (2 : ℕ) - (α ^ (2 : ℕ) * ‖p.1‖ ^ (2 : ℕ) + ‖v‖ ^ (2 : ℕ))) := by
            rw [hinner, hnorm_split]
    _ = ‖p.1‖ ^ (2 : ℕ) * (p.2 * α - u.2) ^ (2 : ℕ) +
          (p.2 ^ (2 : ℕ) - ‖p.1‖ ^ (2 : ℕ)) * ‖v‖ ^ (2 : ℕ) := by
            ring

/-- The Lorentz discriminant is nonnegative for an interior point of the second-order cone
and any direction. -/
theorem discriminant_nonneg
    {p u : E × ℝ} (hp : p ∈ interior (secondOrderCone E : Set (E × ℝ))) :
    0 ≤
      (p.2 * u.2 - inner ℝ p.1 u.1) ^ (2 : ℕ) -
        (p.2 ^ (2 : ℕ) - ‖p.1‖ ^ (2 : ℕ)) * (u.2 ^ (2 : ℕ) - ‖u.1‖ ^ (2 : ℕ)) := by
  by_cases hp1 : p.1 = 0
  · -- In the degenerate branch the discriminant is exactly the square `t² ‖h‖²`.
    rw [secondOrderCone_lorentz_discriminant_zero_branch (p := p) (u := u) hp1]
    positivity
  · let α : ℝ := inner ℝ p.1 u.1 / ‖p.1‖ ^ (2 : ℕ)
    let v : E := u.1 - α • p.1
    -- The nonzero branch is the reverse Cauchy–Schwarz identity plus positivity of each
    -- summand on the interior cone.
    rw [secondOrderCone_lorentz_discriminant_sum_of_squares (p := p) (u := u) hp1]
    have hslack : 0 ≤ p.2 ^ (2 : ℕ) - ‖p.1‖ ^ (2 : ℕ) := by
      exact le_of_lt (slack_pos_of_mem_interior p hp)
    have hparallel :
        0 ≤ ‖p.1‖ ^ (2 : ℕ) * (p.2 * α - u.2) ^ (2 : ℕ) := by
      exact mul_nonneg (sq_nonneg ‖p.1‖) (sq_nonneg (p.2 * α - u.2))
    have horth :
        0 ≤ (p.2 ^ (2 : ℕ) - ‖p.1‖ ^ (2 : ℕ)) * ‖v‖ ^ (2 : ℕ) := by
      exact mul_nonneg hslack (sq_nonneg ‖v‖)
    exact add_nonneg hparallel horth

end LorentzCone
