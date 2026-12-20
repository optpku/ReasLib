/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Data.EReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
public import ReasLib.Analysis.Convex.RecessionCone.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Affine constraints along recession directions

An affine function varies along a ray with slope given by its linear part.
Nonpositivity along a whole ray forces the slope to be nonpositive, so
the function is nonincreasing along that direction at every base point.
A zero slope gives constancy.

For a family of constraints with a finite affine subfamily, a feasible ray
gives this monotonicity on the affine constraints. If common nonincrease
implies constancy on the remaining constraints, their weighted sums are
constant along recession directions of the affine feasible set on which
the remaining constraints are nonincreasing.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 21.
-/

public section

/-- The extended-real view of a real affine map expands along a ray by its linear slope.
If it never increases relative to the base point along that direction, the slope is
nonpositive. A zero slope makes the map constant on every such ray. -/
theorem AffineMap.ereal_ray_expansion_and_slope
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : AffineMap ℝ E ℝ)
    (d : E) :
    (∀ x : E, ∀ t : ℝ, 0 ≤ t →
      ((a (x + t • d) : ℝ) : EReal) = ((a x + t * a.linear d : ℝ) : EReal)) ∧
    ((∀ x : E, ∀ t : ℝ, 0 ≤ t →
      ((a (x + t • d) : ℝ) : EReal) ≤ (a x : EReal)) →
      a.linear d ≤ 0) ∧
    (a.linear d = 0 →
      ∀ x : E, ∀ t : ℝ, 0 ≤ t →
        ((a (x + t • d) : ℝ) : EReal) = (a x : EReal)) := by
  have hExpand :
      ∀ x : E, ∀ t : ℝ, 0 ≤ t →
        ((a (x + t • d) : ℝ) : EReal) = ((a x + t * a.linear d : ℝ) : EReal) := by
    intro x t ht
    -- Expand the affine map on the translated point `x + t • d`.
    have hmap : a (x + t • d) = a x + t * a.linear d := by
      simpa [vadd_eq_add, LinearMap.map_smul, add_comm, add_left_comm, add_assoc,
        mul_comm, mul_left_comm, mul_assoc] using a.map_vadd x (t • d)
    exact congrArg (fun r : ℝ => ((r : ℝ) : EReal)) hmap
  have hMonotoneForcesSlope :
      (∀ x : E, ∀ t : ℝ, 0 ≤ t →
        ((a (x + t • d) : ℝ) : EReal) ≤ (a x : EReal)) →
        a.linear d ≤ 0 := by
    intro hmono
    -- Read the slope from the special case `x = 0`, `t = 1`.
    have hAtOne := hmono 0 1 (by norm_num)
    rw [hExpand 0 1 (by norm_num)] at hAtOne
    have hreal : a 0 + 1 * a.linear d ≤ a 0 := EReal.coe_le_coe_iff.mp hAtOne
    linarith
  have hZeroSlopeGivesConstancy :
      a.linear d = 0 →
        ∀ x : E, ∀ t : ℝ, 0 ≤ t →
          ((a (x + t • d) : ℝ) : EReal) = (a x : EReal) := by
    intro hlin x t ht
    -- Once the slope vanishes, the ray-expansion collapses to equality.
    rw [hExpand x t ht]
    simp [hlin]
  exact ⟨hExpand, hMonotoneForcesSlope, hZeroSlopeGivesConstancy⟩

open scoped BigOperators

/-- If an affine function stays nonpositive along one whole ray,
then its linear part has nonpositive slope along that ray direction. -/
theorem AffineMap.linear_nonpos_of_ray_nonpos
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : AffineMap ℝ E ℝ)
    (x0 d : E)
    (hRay :
      ∀ t : ℝ, 0 ≤ t → ((a (x0 + t • d) : ℝ) : EReal) ≤ (0 : EReal)) :
    a.linear d ≤ 0 := by
  by_contra hSlopePos
  have hSlopePos' : 0 < a.linear d := lt_of_not_ge hSlopePos
  let t : ℝ := (|a x0| + 1) / a.linear d
  have ht : 0 ≤ t := by
    -- The comparison point on the ray uses a nonnegative parameter.
    have hnum : 0 ≤ |a x0| + 1 := by positivity
    exact div_nonneg hnum hSlopePos'.le
  have hExpand :=
    (AffineMap.ereal_ray_expansion_and_slope a d).1
  have hAtT : ((a (x0 + t • d) : ℝ) : EReal) ≤ (0 : EReal) := hRay t ht
  rw [hExpand x0 t ht] at hAtT
  have hAtTReal : a x0 + t * a.linear d ≤ 0 := EReal.coe_le_coe_iff.mp hAtT
  have hSlopeNe : a.linear d ≠ 0 := ne_of_gt hSlopePos'
  have htMul : t * a.linear d = |a x0| + 1 := by
    -- Cancel the positive denominator in the chosen parameter.
    unfold t
    field_simp [hSlopeNe]
  have hPositiveRayValue : 0 < a x0 + t * a.linear d := by
    have hLower : -|a x0| ≤ a x0 := neg_abs_le (a x0)
    rw [htMul]
    linarith
  linarith

/-- If every affine constraint in the finite block stays nonpositive
along a ray from one feasible point, then every constraint in that block is globally
nonincreasing along the ray direction. -/
theorem ReasLib.Analysis.Convex.affineBlock_ray_antitone_of_nonpos
    {n : ℕ} {I : Type*}
    (f : I → (Fin n → ℝ) → EReal)
    (I0 : Finset I)
    (hAffine :
      ∀ i : I, i ∈ I0 →
        ∃ a : AffineMap ℝ (Fin n → ℝ) ℝ, ∀ x : Fin n → ℝ, f i x = (a x : EReal))
    (x0 d : Fin n → ℝ)
    (hRay :
      ∀ i : I, i ∈ I0 →
        ∀ t : ℝ, 0 ≤ t → f i (x0 + t • d) ≤ (0 : EReal)) :
    ∀ i : I, i ∈ I0 →
      ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x := by
  intro i hi x t ht
  rcases hAffine i hi with ⟨a, ha⟩
  have hSlope : a.linear d ≤ 0 := by
    -- First read the sign of the slope from one feasible ray.
    apply AffineMap.linear_nonpos_of_ray_nonpos a x0 d
    intro s hs
    simpa [ha] using hRay i hi s hs
  have hExpand :=
    (AffineMap.ereal_ray_expansion_and_slope a d).1
  rw [ha (x + t • d), ha x, hExpand x t ht]
  -- Then the affine expansion and the slope sign give the desired monotonicity.
  have hReal : a x + t * a.linear d ≤ a x := by
    nlinarith [hSlope, ht]
  exact_mod_cast hReal

/-- Once the affine block is globally monotone along a direction,
the weaker recession hypothesis upgrades monotonicity on the remaining indices to constancy. -/
theorem ReasLib.Analysis.Convex.outsideBlock_ray_const_of_nonpos
    {n : ℕ} {I : Type*}
    (f : I → (Fin n → ℝ) → EReal)
    (I0 : Finset I)
    (hAffine :
      ∀ i : I, i ∈ I0 →
        ∃ a : AffineMap ℝ (Fin n → ℝ) ℝ, ∀ x : Fin n → ℝ, f i x = (a x : EReal))
    (hConstOutside :
      ∀ d : Fin n → ℝ,
        (∀ i : I, ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x) →
          ∀ i : I, i ∉ I0 →
            ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) = f i x)
    (x0 d : Fin n → ℝ)
    (hRay :
      ∀ i : I, i ∈ I0 →
        ∀ t : ℝ, 0 ≤ t → f i (x0 + t • d) ≤ (0 : EReal))
    (hOutsideMono :
      ∀ i : I, i ∉ I0 →
        ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x) :
    ∀ i : I, i ∉ I0 →
      ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) = f i x := by
  have hMonoAll :
      ∀ i : I, ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x := by
    intro i x t ht
    by_cases hi : i ∈ I0
    · exact
        ReasLib.Analysis.Convex.affineBlock_ray_antitone_of_nonpos
          f I0 hAffine x0 d hRay i hi x t ht
    · exact hOutsideMono i hi x t ht
  exact hConstOutside d hMonoAll

/-- Once a recession direction preserves the affine-feasible set,
monotonicity on the outside block upgrades to constancy there. -/
theorem ReasLib.Analysis.Convex.outsideBlock_ray_const_of_mem_recession
    {n : ℕ} {I : Type*}
    (f : I → (Fin n → ℝ) → EReal)
    (I0 : Finset I)
    (hAffine :
      ∀ i : I, i ∈ I0 →
        ∃ a : AffineMap ℝ (Fin n → ℝ) ℝ, ∀ x : Fin n → ℝ, f i x = (a x : EReal))
    (hConstOutside :
      ∀ d : Fin n → ℝ,
        (∀ i : I, ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x) →
          ∀ i : I, i ∉ I0 →
            ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) = f i x)
    (hAne : ({x : Fin n → ℝ | ∀ i : I, i ∈ I0 → f i x ≤ (0 : EReal)} : Set (Fin n → ℝ)).Nonempty)
    {d : Fin n → ℝ}
    (hdA : d ∈ Set.rayRecessionCone ℝ {x : Fin n → ℝ | ∀ i : I, i ∈ I0 → f i x ≤ (0 : EReal)})
    (hOutsideMono :
      ∀ i : I, i ∉ I0 →
        ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x) :
    ∀ i : I, i ∉ I0 →
      ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) = f i x := by
  rcases hAne with ⟨x0, hx0⟩
  have hRay :
      ∀ i : I, i ∈ I0 →
        ∀ t : ℝ, 0 ≤ t → f i (x0 + t • d) ≤ (0 : EReal) := by
    intro i hi t ht
    -- Recession of the affine-feasible set keeps the chosen feasible point on the ray.
    exact Set.mem_rayRecessionCone_iff.mp hdA hx0 t ht i hi
  -- Feed the ray control on the affine block into the previously isolated constancy step.
  exact ReasLib.Analysis.Convex.outsideBlock_ray_const_of_nonpos
    f I0 hAffine hConstOutside x0 d hRay hOutsideMono

/-- Along a recession direction of the affine-feasible block, any
weighted outside-subtype sum is constant as soon as each outside term is monotone there. -/
theorem ReasLib.Analysis.Convex.outsideBlock_weightedSum_ray_const
    {n m : ℕ} {I : Type*}
    (f : I → (Fin n → ℝ) → EReal)
    (I0 : Finset I)
    (hAffine :
      ∀ i : I, i ∈ I0 →
        ∃ a : AffineMap ℝ (Fin n → ℝ) ℝ, ∀ x : Fin n → ℝ, f i x = (a x : EReal))
    (hConstOutside :
      ∀ d : Fin n → ℝ,
        (∀ i : I, ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x) →
          ∀ i : I, i ∉ I0 →
            ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) = f i x)
    (hAne : ({x : Fin n → ℝ | ∀ i : I, i ∈ I0 → f i x ≤ (0 : EReal)} : Set (Fin n → ℝ)).Nonempty)
    (idx : Fin m → {i : I // i ∉ I0})
    (w : Fin m → ℝ)
    {d : Fin n → ℝ}
    (hdA : d ∈ Set.rayRecessionCone ℝ {x : Fin n → ℝ | ∀ i : I, i ∈ I0 → f i x ≤ (0 : EReal)})
    (hOutsideMono :
      ∀ i : I, i ∉ I0 →
        ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → f i (x + t • d) ≤ f i x) :
    ∀ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t →
      ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j).1 (x + t • d) =
        ∑ j : Fin m, ((w j : ℝ) : EReal) * f (idx j).1 x := by
  intro x t ht
  -- First upgrade outside monotonicity to coordinatewise constancy along the recession ray.
  have hCoordConst :
      ∀ j : Fin m, ∀ s : ℝ, 0 ≤ s →
        f (idx j).1 (x + s • d) = f (idx j).1 x := by
    intro j s hs
    exact
      ReasLib.Analysis.Convex.outsideBlock_ray_const_of_mem_recession
        f I0 hAffine hConstOutside hAne hdA hOutsideMono (idx j).1 (idx j).2 x s hs
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (((w j : ℝ) : EReal) * ·) (hCoordConst j t ht)

/-- An affine map on a real module that is nonnegative everywhere has zero
linear part, hence is constant. -/
theorem AffineMap.eq_at_zero_of_nonneg
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : AffineMap ℝ E ℝ)
    (hNonneg : ∀ x : E, 0 ≤ a x) :
    ∀ x : E, a x = a 0 := by
  have hLinearZero : ∀ d : E, a.linear d = 0 := by
    intro d
    have hRayForward :
        ∀ t : ℝ, 0 ≤ t → ((((-a) (0 + t • d) : ℝ) : EReal)) ≤ (0 : EReal) := by
      intro t ht
      have hreal : (-a) (0 + t • d) ≤ 0 := by
        simpa using (neg_nonpos.mpr (hNonneg (0 + t • d)))
      exact_mod_cast hreal
    have hRayBackward :
        ∀ t : ℝ, 0 ≤ t → ((((-a) (0 + t • (-d)) : ℝ) : EReal)) ≤ (0 : EReal) := by
      intro t ht
      have hreal : (-a) (0 + t • (-d)) ≤ 0 := by
        simpa using (neg_nonpos.mpr (hNonneg (0 + t • (-d))))
      exact_mod_cast hreal
    have hSlopeForward : (-a).linear d ≤ 0 :=
      AffineMap.linear_nonpos_of_ray_nonpos (-a) 0 d hRayForward
    have hSlopeBackward : (-a).linear (-d) ≤ 0 :=
      AffineMap.linear_nonpos_of_ray_nonpos (-a) 0 (-d) hRayBackward
    have hge : 0 ≤ a.linear d := by
      have : -(a.linear d) ≤ 0 := by simpa using hSlopeForward
      linarith
    have hle : a.linear d ≤ 0 := by
      simpa using hSlopeBackward
    exact le_antisymm hle hge
  intro x
  -- Vanishing linear part forces translation-invariance in the direction `x`.
  have hxConstE : ((a (0 + (1 : ℝ) • x) : ℝ) : EReal) = (a 0 : EReal) :=
    (AffineMap.ereal_ray_expansion_and_slope a x).2.2
      (hLinearZero x) 0 1 (by norm_num)
  exact EReal.coe_eq_coe_iff.mp (by simpa using hxConstE)
