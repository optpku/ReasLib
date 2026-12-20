/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import ReasLib.LinearAlgebra.Hyperplane
public import ReasLib.Topology.MetricSpace.BestApproximation

/-!
# Affine hyperplanes in real inner product spaces

The affine hyperplane determined by a normal vector and an offset, expressed as the
level set of the associated inner-product functional.
-/

universe u

open scoped RealInnerProductSpace

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine hyperplane with normal vector `a` and offset `b`, the set of points `x` in a
real inner product space whose inner product with `a` equals `b`. -/
public noncomputable def hyperplane (a : E) (b : ℝ) : AffineSubspace ℝ E :=
  (affineSpan ℝ ({b} : Set ℝ)).comap (((innerSL ℝ a).toLinearMap).toAffineMap)

/-- A point lies in the affine hyperplane `hyperplane a b` exactly when its inner product
with the normal vector `a` equals the offset `b`. -/
@[simp] public theorem mem_hyperplane_iff (a : E) (b : ℝ) (x : E) :
    x ∈ hyperplane a b ↔ ⟪a, x⟫ = b := by
  rw [hyperplane, AffineSubspace.mem_comap]
  simp

namespace AffineSubspace

/-- In a finite-dimensional real inner product space, a proper affine subspace `A` with
`xbar ∈ A` admits a nonzero normal orthogonal to every displacement `x - xbar` in `A`. -/
public theorem exists_nonzero_normal_of_ne_top [FiniteDimensional ℝ E]
    (A : AffineSubspace ℝ E) (xbar : E) (hxbar : xbar ∈ A) (hA_ne_top : A ≠ ⊤) :
    ∃ p : E, p ≠ 0 ∧ ∀ x ∈ A, ⟪p, x - xbar⟫ = (0 : ℝ) := by
  have hdir_ne_top : A.direction ≠ ⊤ := by
    -- If the direction were all of `E`, the affine subspace itself would already be `⊤`.
    intro hdir_top
    apply hA_ne_top
    exact (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨xbar, hxbar⟩).mp hdir_top
  have horth_ne_bot : A.directionᗮ ≠ ⊥ := by
    -- A proper direction has a nontrivial orthogonal complement.
    intro horth_bot
    apply hdir_ne_top
    exact Submodule.orthogonal_eq_bot_iff.mp horth_bot
  obtain ⟨p, hp_mem, hp_ne_zero⟩ := A.directionᗮ.ne_bot_iff.mp horth_ne_bot
  refine ⟨p, hp_ne_zero, ?_⟩
  intro x hx
  -- Anchored differences of points in the affine subspace lie in its direction.
  have hx_vsub : x - xbar ∈ A.direction := AffineSubspace.vsub_mem_direction hx hxbar
  exact ((Submodule.mem_orthogonal' A.direction p).1 hp_mem) (x - xbar) hx_vsub

end AffineSubspace

@[expose] public section

/-- The level set of the real inner-product functional `x ↦ ⟪x, u⟫_ℝ` at `η`. -/
noncomputable def innerProductLevelSet (u : E) (η : ℝ) : Set E :=
  LinearMap.levelSet (innerSLFlip ℝ u).toLinearMap η

/-- The inner-product level set is the fiber of the real linear functional
`x ↦ ⟪x, u⟫_ℝ` at `η`. -/
theorem innerProductLevelSet_eq_levelSet (u : E) (η : ℝ) :
    innerProductLevelSet u η = LinearMap.levelSet (innerSLFlip ℝ u).toLinearMap η :=
  rfl

/-- A point `x` lies in the inner-product level set at `η` exactly when
`⟪x, u⟫_ℝ = η`. -/
theorem mem_innerProductLevelSet_iff {u x : E} {η : ℝ} :
    x ∈ innerProductLevelSet u η ↔ ⟪x, u⟫ = η := by
  rw [innerProductLevelSet, LinearMap.mem_levelSet_iff]
  change (innerSLFlip ℝ u) x = η ↔ _
  rw [innerSLFlip_apply_apply]

/-- A point `x` belongs to the level set with normal `p` at level `α` exactly when
`⟪p, x⟫ = α`. -/
@[simp] theorem mem_innerProductLevelSet_iff_inner_left {p x : E} {α : ℝ} :
    x ∈ innerProductLevelSet p α ↔ ⟪p, x⟫ = α := by
  rw [mem_innerProductLevelSet_iff, real_inner_comm x p]

/-- A point `x` lies in the level set through `xbar` with normal `p` exactly when the
displacement `x - xbar` is orthogonal to `p`. -/
theorem mem_innerProductLevelSet_iff_sub_eq_zero {p xbar x : E} :
    x ∈ innerProductLevelSet p ⟪p, xbar⟫ ↔ ⟪p, x - xbar⟫ = (0 : ℝ) := by
  rw [mem_innerProductLevelSet_iff_inner_left, inner_sub_right, sub_eq_zero]

/-- The level set through `xbar` with normal `p` consists of the points whose displacement
from `xbar` is orthogonal to `p`. -/
theorem innerProductLevelSet_eq_setOf_sub_eq_zero (p xbar : E) :
    innerProductLevelSet p ⟪p, xbar⟫ = { x | ⟪p, x - xbar⟫ = (0 : ℝ) } := by
  ext x
  exact mem_innerProductLevelSet_iff_sub_eq_zero

/-- Every level set of a continuous real inner-product functional is closed. -/
theorem isClosed_innerProductLevelSet (u : E) (η : ℝ) :
    IsClosed (innerProductLevelSet u η) := by
  -- The defining equation gives the preimage of the closed singleton `{η}`.
  have hlevel : innerProductLevelSet u η = (innerSLFlip ℝ u) ⁻¹' ({η} : Set ℝ) := by
    ext x
    rw [mem_innerProductLevelSet_iff, Set.mem_preimage, Set.mem_singleton_iff,
      innerSLFlip_apply_apply]
  rw [hlevel]
  exact isClosed_singleton.preimage (innerSLFlip ℝ u).continuous

/-- The hyperplane through `x` with normal vector `u`, given by the level set
`{y | ⟪y, u⟫_ℝ = ⟪x, u⟫_ℝ}`. -/
noncomputable def innerProductLevelSetThrough (x u : E) : Set E :=
  innerProductLevelSet u (inner ℝ x u)

/-- A point `y` lies in the hyperplane through `x` with normal vector `u` exactly when
their inner products with `u` agree. -/
theorem mem_innerProductLevelSetThrough_iff {x u y : E} :
    y ∈ innerProductLevelSetThrough x u ↔ ⟪y, u⟫ = ⟪x, u⟫ := by
  rw [innerProductLevelSetThrough, mem_innerProductLevelSet_iff]

end

section

open WithLp

variable {ι : Type*} [Fintype ι]

/-- The pullback of an affine hyperplane to the coordinate space `ι → ℝ` along the
canonical `L²` equivalence `toLp 2`. -/
public noncomputable def coordinateHyperplane (a : ι → ℝ) (b : ℝ) : Set (ι → ℝ) :=
  (toLp 2) ⁻¹' (hyperplane (toLp 2 a) b : Set (EuclideanSpace ℝ ι))

/-- A coordinate vector `x` lies in `coordinateHyperplane a b` exactly when
`dotProduct a x = b`. -/
@[simp] public theorem mem_coordinateHyperplane_iff (a x : ι → ℝ) (b : ℝ) :
    x ∈ coordinateHyperplane a b ↔ dotProduct a x = b := by
  change toLp 2 x ∈ hyperplane (toLp 2 a) b ↔ dotProduct a x = b
  rw [mem_hyperplane_iff]
  rw [show inner ℝ (toLp 2 a) (toLp 2 x) = dotProduct a x by
    simpa [dotProduct_comm] using (EuclideanSpace.inner_toLp_toLp a x)]

/-- Pulling the coordinate hyperplane back along `ofLp` recovers the intrinsic Euclidean
hyperplane with normal `toLp 2 a` and offset `b`. -/
public lemma preimage_coordinateHyperplane_eq_hyperplane (a : (ι → ℝ)) (b : ℝ) :
    ((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' coordinateHyperplane a b) =
      (hyperplane (toLp 2 a) b : Set (EuclideanSpace ℝ ι)) := by
  -- Unfold the coordinate view and cancel the `ofLp`/`toLp` transport on the Euclidean owner.
  ext y
  simp [coordinateHyperplane]

end

@[expose] public section

/-- The normal-direction correction `x + ((z - ⟪a, x⟫) / α) • a` with arbitrary scalar
parameter `α`. For `α = ‖a‖²` and nonzero `a`, it has inner product `z` with `a`. -/
noncomputable def rank_one_section (a x : E) (α z : ℝ) : E :=
  x + (((z - ⟪a, x⟫) / α) • a)

/-- For a nonzero normal vector, the normalized rank-one correction has the prescribed
inner product with that vector. -/
lemma inner_rank_one_section_eq (a x : E) (ha : a ≠ 0) (z : ℝ) :
    ⟪a, rank_one_section a x (‖a‖ ^ 2) z⟫ = z := by
  have hα : ‖a‖ ^ 2 ≠ 0 := by
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  -- Expand the section and collapse the rank-one correction with `⟪a, a⟫ = ‖a‖²`.
  calc
    ⟪a, rank_one_section a x (‖a‖ ^ 2) z⟫
        = ⟪a, x⟫ + ((z - ⟪a, x⟫) / (‖a‖ ^ 2)) * ⟪a, a⟫ := by
            simp [rank_one_section, inner_add_right, real_inner_smul_right]
    _ = ⟪a, x⟫ + ((z - ⟪a, x⟫) / (‖a‖ ^ 2)) * (‖a‖ ^ 2) := by
            rw [real_inner_self_eq_norm_sq]
    _ = z := by
            field_simp [hα]
            ring

/-- For a nonzero normal vector, the squared displacement splits into the squared
normalized rank-one correction and the squared orthogonal residual. -/
lemma rank_one_section_norm_sq_split (a x u : E) (ha : a ≠ 0) :
    ‖u - x‖ ^ (2 : ℕ) =
      ‖rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫ - x‖ ^ (2 : ℕ) +
        ‖u - rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫‖ ^ (2 : ℕ) := by
  let c : E := (((⟪a, u⟫ - ⟪a, x⟫) / (‖a‖ ^ 2)) • a)
  let r : E := u - rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫
  have horth : inner ℝ c r = 0 := by
    have hr : inner ℝ a r = 0 := by
      -- The residual stays in the kernel of the rank-one functional.
      calc
        inner ℝ a r = ⟪a, u⟫ - ⟪a, rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫⟫ := by
            simp [r, inner_sub_right]
        _ = 0 := by
            simp [inner_rank_one_section_eq a x ha ⟪a, u⟫]
    -- Orthogonality follows because `c` is a scalar multiple of `a`.
    calc
      inner ℝ c r = ((⟪a, u⟫ - ⟪a, x⟫) / (‖a‖ ^ 2)) * inner ℝ a r := by
          rw [show c = (((⟪a, u⟫ - ⟪a, x⟫) / (‖a‖ ^ 2)) • a) by rfl, real_inner_smul_left]
      _ = 0 := by simp [hr]
  have hdecomp : u - x = c + r := by
    -- This is the explicit affine-fiber decomposition around the section point.
    simp [c, r, rank_one_section, sub_eq_add_neg, add_left_comm, add_comm]
  have hsplit :
      ‖u - x‖ ^ (2 : ℕ) = ‖c‖ ^ (2 : ℕ) + ‖r‖ ^ (2 : ℕ) := by
    -- Apply the real Pythagorean identity to the orthogonal decomposition.
    calc
      ‖u - x‖ ^ (2 : ℕ) = ‖c + r‖ ^ (2 : ℕ) := by rw [hdecomp]
      _ = ‖c‖ ^ (2 : ℕ) + 2 * inner ℝ c r + ‖r‖ ^ (2 : ℕ) := norm_add_sq_real _ _
      _ = ‖c‖ ^ (2 : ℕ) + ‖r‖ ^ (2 : ℕ) := by simp [horth]
  have hc_eq : rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫ - x = c := by
    simp [rank_one_section, c]
  simpa [r, hc_eq] using hsplit

end

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a nonzero normal vector `u`, subtracting the normal correction from `x` sends it
onto the closed hyperplane with normal `u` and offset `η`. -/
private lemma orthogonal_foot_mem_closedHyperplane (x u : H) (η : ℝ) (hu : u ≠ 0) :
    x - ((⟪x, u⟫ - η) / ‖u‖ ^ 2) • u ∈ innerProductLevelSet u η := by
  have hscalar : (η - ⟪x, u⟫) / ‖u‖ ^ 2 = -((⟪x, u⟫ - η) / ‖u‖ ^ 2) := by
    rw [← neg_sub (⟪x, u⟫) η, neg_div]
  have hfoot : rank_one_section u x (‖u‖ ^ 2) η =
      x - ((⟪x, u⟫ - η) / ‖u‖ ^ 2) • u := by
    rw [rank_one_section, real_inner_comm x u, hscalar, neg_smul]
    exact (sub_eq_add_neg x _).symm
  rw [mem_innerProductLevelSet_iff, ← hfoot]
  exact (real_inner_comm u _).trans (inner_rank_one_section_eq u x hu η)

/-- The distance from `x` to its orthogonal foot on
`innerProductLevelSet u η` is the normalized absolute inner-product defect. -/
private lemma dist_to_orthogonal_foot_eq_abs_inner_sub_div_norm (x u : H) (η : ℝ) (hu : u ≠ 0) :
    dist x (x - ((⟪x, u⟫ - η) / ‖u‖ ^ 2) • u) = |⟪x, u⟫ - η| / ‖u‖ := by
  have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  -- Collapse the distance to the norm of the normal correction vector.
  calc
    dist x (x - ((⟪x, u⟫ - η) / ‖u‖ ^ 2) • u)
        = ‖((⟪x, u⟫ - η) / ‖u‖ ^ 2) • u‖ := by
            rw [dist_eq_norm]
            simp
    _ = |(⟪x, u⟫ - η) / ‖u‖ ^ 2| * ‖u‖ := by
            rw [norm_smul, Real.norm_eq_abs]
    _ = (|⟪x, u⟫ - η| / (‖u‖ ^ 2)) * ‖u‖ := by
            rw [abs_div, abs_of_nonneg (sq_nonneg ‖u‖)]
    _ = |⟪x, u⟫ - η| / ‖u‖ := by
            field_simp [pow_two, hu_norm]

/-- For a nonzero normal vector `u`, every point of `innerProductLevelSet u η` is at least the
normalized absolute inner-product defect away from `x`. -/
private lemma abs_inner_sub_div_norm_le_dist_of_mem_closedHyperplane
    (x y u : H) (η : ℝ) (hu : u ≠ 0) (hy : y ∈ innerProductLevelSet u η) :
    |⟪x, u⟫ - η| / ‖u‖ ≤ dist x y := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hy_eq : ⟪y, u⟫ = η := mem_innerProductLevelSet_iff.mp hy
  have hinner : ⟪x, u⟫ - η = ⟪x - y, u⟫ := by
    calc
      ⟪x, u⟫ - η = ⟪x, u⟫ - ⟪y, u⟫ := by
        rw [hy_eq]
      _ = ⟪x - y, u⟫ := by
        rw [inner_sub_left]
  have hcs : |⟪x - y, u⟫| ≤ ‖x - y‖ * ‖u‖ := abs_real_inner_le_norm (x - y) u
  have hdiv : |⟪x - y, u⟫| / ‖u‖ ≤ ‖x - y‖ := by
    exact (div_le_iff₀ hu_pos).2 hcs
  -- Replace the inner-product defect by the hyperplane equation and identify distance with a norm.
  simpa [hinner, dist_eq_norm] using hdiv

/-- The distance from `x` to the closed hyperplane `innerProductLevelSet u η` with nonzero
normal `u` is the absolute inner-product defect `⟪x, u⟫ - η` divided by `‖u‖`. -/
public theorem Metric.infDist_innerProductLevelSet (x u : H) (η : ℝ) (hu : u ≠ 0) :
    Metric.infDist x (innerProductLevelSet u η) = |⟪x, u⟫ - η| / ‖u‖ := by
  let p := x - ((⟪x, u⟫ - η) / ‖u‖ ^ 2) • u
  have hp : p ∈ innerProductLevelSet u η := by
    simpa [p] using orthogonal_foot_mem_closedHyperplane x u η hu
  have hs : (innerProductLevelSet u η).Nonempty := ⟨p, hp⟩
  have hupper : Metric.infDist x (innerProductLevelSet u η) ≤ |⟪x, u⟫ - η| / ‖u‖ := by
    -- The explicit projection witness gives the required upper bound.
    calc
      Metric.infDist x (innerProductLevelSet u η) ≤ dist x p := Metric.infDist_le_dist_of_mem hp
      _ = |⟪x, u⟫ - η| / ‖u‖ := by
        simpa [p] using dist_to_orthogonal_foot_eq_abs_inner_sub_div_norm x u η hu
  have hlower : |⟪x, u⟫ - η| / ‖u‖ ≤ Metric.infDist x (innerProductLevelSet u η) := by
    -- Every point of the hyperplane satisfies the Cauchy-Schwarz lower bound.
    rw [Metric.le_infDist hs]
    intro y hy
    exact abs_inner_sub_div_norm_le_dist_of_mem_closedHyperplane x y u η hu hy
  exact le_antisymm hupper hlower

/-- In a real inner product space, correcting `x` along a nonzero normal `u`
gives a best approximation to `x` on the level set at offset `η`. -/
public theorem isBestApproximation_innerProductLevelSet_orthogonalFoot
    (u : H) (η : ℝ) (hu : u ≠ 0) (x : H) :
    IsBestApproximation x (innerProductLevelSet u η)
      (x - ((⟪x, u⟫ - η) / ‖u‖ ^ 2) • u) := by
  rw [isBestApproximation_iff_mem_and_dist_eq_infDist]
  refine ⟨orthogonal_foot_mem_closedHyperplane x u η hu, ?_⟩
  rw [dist_to_orthogonal_foot_eq_abs_inner_sub_div_norm x u η hu,
    Metric.infDist_innerProductLevelSet x u η hu]

end
