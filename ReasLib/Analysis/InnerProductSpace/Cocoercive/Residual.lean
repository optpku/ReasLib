/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.Cocoercive
public import ReasLib.Analysis.InnerProductSpace.FirmlyNonexpansive
public import ReasLib.Analysis.Normed.AveragedMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cocoercivity, residuals, and averaged maps

On a subset of a real inner product space, a map `T` is nonexpansive exactly when
its residual `Id - T` is `1 / 2`-cocoercive. For `β > 0`, `β`-cocoercivity of
`T` is equivalent to firm nonexpansiveness of `β • T`, or equivalently to that
scaled map being `1 / 2`-averaged.

For a step size `γ ∈ (0, 2β)`, the same cocoercivity condition is equivalent to
the forward step `Id - γ • T` being averaged with parameter `γ / (2β)`.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces*, Chapter 4.
-/

namespace CocoerciveOn

universe u

variable {H : Type u} [NormedAddCommGroup H]

/-- On a subtype domain, `LipschitzWith 1` is exactly the pairwise nonexpansive norm inequality. -/
private lemma lipschitzWith_one_iff_pairwise_norm_sub_le {D : Set H} {T : D → H} :
    LipschitzWith 1 T ↔ ∀ x y : D, ‖T x - T y‖ ≤ ‖(x : H) - y‖ := by
  rw [lipschitzWith_iff_dist_le_mul]
  simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm]

/-- Comparing squared norms is equivalent to comparing norms. -/
private lemma norm_sq_le_norm_sq_iff {a b : H} : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 ↔ ‖a‖ ≤ ‖b‖ :=
  sq_le_sq₀ (norm_nonneg a) (norm_nonneg b)

section

variable [InnerProductSpace ℝ H]

/-- The residual `1 / 2`-cocoercivity inequality is equivalent to the squared nonexpansive
estimate after expanding the quadratic terms. -/
private lemma residual_quadratic_expansion {D : Set H} (T : D → H) (x y : D) :
    ((1 / 2 : ℝ) * ‖residualMap D T x - residualMap D T y‖ ^ 2 ≤
        inner ℝ ((x : H) - y) (residualMap D T x - residualMap D T y)) ↔
      ‖T x - T y‖ ^ 2 ≤ ‖((x : H) - y)‖ ^ 2 := by
  let u : H := (x : H) - y
  let v : H := T x - T y
  have h_residual : residualMap D T x - residualMap D T y = u - v := by
    change (((x : H) - T x) - (y - T y)) = u - v
    simp [u, v, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  rw [h_residual]
  change ((1 / 2 : ℝ) * ‖u - v‖ ^ 2 ≤ inner ℝ u (u - v)) ↔ ‖v‖ ^ 2 ≤ ‖u‖ ^ 2
  have h_expand : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := by
    simpa using norm_sub_sq_real u v
  have h_inner : inner ℝ u (u - v) = ‖u‖ ^ 2 - inner ℝ u v := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  constructor <;> intro h <;> nlinarith [h, h_expand, h_inner]

/-- The residual map is `1 / 2`-cocoercive exactly when the map is pairwise nonexpansive in
norm. -/
private lemma residualMap_cocoerciveOn_half_iff_pairwise_norm_sub_le {D : Set H} {T : D → H} :
    CocoerciveOn (1 / 2 : ℝ) D (residualMap D T) ↔
      ∀ x y : D, ‖T x - T y‖ ≤ ‖(x : H) - y‖ := by
  constructor
  · intro h x y
    have hsq :
        ‖T x - T y‖ ^ 2 ≤ ‖((x : H) - y)‖ ^ 2 := by
      exact (residual_quadratic_expansion T x y).mp (h.ineq x y)
    exact (norm_sq_le_norm_sq_iff).mp hsq
  · intro h
    refine ⟨by norm_num, ?_⟩
    intro x y
    have hsq :
        ‖T x - T y‖ ^ 2 ≤ ‖((x : H) - y)‖ ^ 2 := by
      exact (norm_sq_le_norm_sq_iff).mpr (h x y)
    exact (residual_quadratic_expansion T x y).mpr hsq

/-- A map on a subset of a real inner product space is nonexpansive exactly
when its residual map `Id - T` is `1 / 2`-cocoercive. -/
public theorem lipschitzWith_one_iff_residualMap_half {D : Set H} (T : D → H) :
    LipschitzWith 1 T ↔ CocoerciveOn (1 / 2 : ℝ) D (residualMap D T) := by
  rw [lipschitzWith_one_iff_pairwise_norm_sub_le,
    residualMap_cocoerciveOn_half_iff_pairwise_norm_sub_le]

/-- For `β > 0`, a map `T` on a subset of a real inner product space is `β`-cocoercive
exactly when the scaled map `x ↦ β • T x` is firmly nonexpansive. -/
public theorem iff_firmlyNonexpansiveOn_smul {D : Set H} {β : ℝ} (hβ : 0 < β)
    (T : D → H) :
    CocoerciveOn β D T ↔ SubtypeFirmness.FirmlyNonexpansiveOn D (fun x : D ↦ β • T x) := by
  rw [CocoerciveOn, SubtypeFirmness.firmlyNonexpansiveOn_iff, and_iff_right hβ]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  -- Scaling the output difference multiplies the squared norm by β² and the inner product by β.
  have hnorm : ‖β • T x - β • T y‖ ^ 2 = β * (β * ‖T x - T y‖ ^ 2) := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
    ring
  have hinner :
      inner ℝ ((x : H) - y) (β • T x - β • T y) =
        β * inner ℝ ((x : H) - y) (T x - T y) := by
    rw [← smul_sub, real_inner_smul_right]
  rw [hnorm, hinner, mul_le_mul_iff_right₀ hβ]

/-- For `β > 0`, a map `T` on a subset of a real inner product space is `β`-cocoercive
if and only if the scaled map `x ↦ β • T x` is `1 / 2`-averaged. -/
public theorem iff_smul_averagedWith_half {D : Set H} {β : ℝ} (hβ : 0 < β) (T : D → H) :
    CocoerciveOn β D T ↔ AveragedWith (1 / 2 : ℝ) (fun x : D ↦ β • T x) :=
  (iff_firmlyNonexpansiveOn_smul hβ T).trans
    (SubtypeFirmness.firmlyNonexpansiveOn_iff_averagedWith_half (fun x : D ↦ β • T x))

/-- For positive `β` and `γ` with `α = γ / (2 * β)`, the reflector of the residual of
`β • T` is the inverse affine transform of `x ↦ x - γ • T x` at weight `α`.
Both maps send `x` to `x - (2 * β) • T x`. -/
private lemma reflected_residual_smul_eq_averaging_transform {D : Set H} {β γ α : ℝ}
    (_hβ : 0 < β) (hγ : 0 < γ) (hα : α = γ / (2 * β)) (T : D → H) :
    reflectedMap D (residualMap D (fun x : D ↦ β • T x)) =
      fun x : D ↦ (1 - 1 / α) • (x : H) + (1 / α) • ((x : H) - γ • T x) := by
  funext x
  have hcoeff : (1 / α) * γ = 2 * β := by
    rw [hα, one_div_div, div_mul_cancel₀ _ hγ.ne']
  have hsum : (1 - 1 / α) + 1 / α = (1 : ℝ) := by ring
  calc
    reflectedMap D (residualMap D (fun x : D ↦ β • T x)) x
        = (x : H) - (2 * β) • T x := by
          rw [reflectedMap, residualMap, smul_sub, smul_smul, two_smul]
          abel
    _ = (1 - 1 / α) • (x : H) + (1 / α) • ((x : H) - γ • T x) := by
      rw [smul_sub, smul_smul, ← add_sub_assoc, ← add_smul, hsum, one_smul, hcoeff]

/-- On a subset `D` of a real inner product space, a map `T : D → H` is
`β`-cocoercive if and only if the map `x ↦ x - γ • T x` is `γ / (2 * β)`-averaged whenever
`0 < β` and `γ ∈ ]0, 2β[`. -/
public theorem iff_averagedWith_id_sub_smul
    {D : Set H} {β γ : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (2 * β)) (T : D → H) :
    CocoerciveOn β D T ↔
      AveragedWith (γ / (2 * β)) (fun x : D ↦ (x : H) - γ • T x) := by
  let α : ℝ := γ / (2 * β)
  let S : D → H := fun x : D ↦ β • T x
  let R : D → H := residualMap D S
  let U : D → H := fun x : D ↦ (x : H) - γ • T x
  have htwoβ : 0 < 2 * β := mul_pos (by norm_num) hβ
  have hαmem : α ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hγ.1 htwoβ, (div_lt_one htwoβ).2 hγ.2⟩
  have htransform :
      reflectedMap D R =
        fun x : D ↦ (1 - 1 / α) • (x : H) + (1 / α) • U x :=
    reflected_residual_smul_eq_averaging_transform hβ hγ.1 rfl T
  -- The inverse affine companion is nonexpansive exactly when the scaled residual is firm.
  change CocoerciveOn β D T ↔ AveragedWith α U
  rw [iff_firmlyNonexpansiveOn_smul hβ T, averagedWith_iff_lipschitz_transform hαmem,
    ← htransform, SubtypeFirmness.lipschitzWith_reflectedMap_iff]
  exact (firmlyNonexpansiveOn_residualMap_iff D S).symm

end

end CocoerciveOn
