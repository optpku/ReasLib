/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.InnerPolarCone
public import ReasLib.Analysis.InnerProductSpace.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Projection onto a cone and its polar

A point of a pointed cone is a best approximation exactly when its residual is
orthogonal to it and lies in the inner polar cone. For a closed cone in a real
Hilbert space, this yields Moreau's decomposition into orthogonal projections
onto the cone and its polar. The module also gives a squared distance identity
and strict norm and inner product inequalities under nonzero residual hypotheses.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2nd ed., 2017), Chapter 6.
-/

public section

open scoped InnerProductSpace Pointwise Set

universe u

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The best approximations to `x` from a pointed cone `K` are exactly the points `p ∈ K`
whose residual `x - p` is orthogonal to `p` and belongs to the inner polar cone of `K`. -/
theorem PointedCone.isBestApproximation_iff_mem_and_polar
    (K : PointedCone ℝ 𝓗) {x p : 𝓗} :
    IsBestApproximation x (K : Set 𝓗) p ↔
      p ∈ K ∧ ⟪x - p, p⟫_ℝ = 0 ∧ x - p ∈ (K : Set 𝓗)ᵒ⊖ := by
  rw [isBestApproximation_iff_mem_and_inner_sub_right_nonpos K.convex,
    Set.mem_polarCone_iff_forall_inner_nonpos]
  constructor
  · rintro ⟨hp, hvar⟩
    -- Testing at zero and twice `p` gives the two signs of the same inner product.
    have hnonneg : 0 ≤ ⟪p, x - p⟫_ℝ := by
      simpa only [zero_sub, inner_neg_left, neg_nonpos] using hvar 0 K.zero_mem
    have htwo : (2 : ℝ) • p ∈ K :=
      K.smul_mem (by norm_num) hp
    have hnonpos : ⟪p, x - p⟫_ℝ ≤ 0 := by
      simpa only [two_smul, add_sub_cancel_right] using hvar ((2 : ℝ) • p) htwo
    have horth := le_antisymm hnonpos hnonneg
    refine ⟨hp, (real_inner_comm p (x - p)).trans horth, ?_⟩
    intro y hy
    simpa only [inner_sub_left, horth, sub_zero] using hvar y hy
  · rintro ⟨hp, horth, hpolar⟩
    refine ⟨hp, ?_⟩
    intro y hy
    have horth' := (real_inner_comm (x - p) p).trans horth
    simpa only [inner_sub_left, horth', sub_zero] using hpolar y hy

namespace ProperCone

variable [CompleteSpace 𝓗]

/-- The carrier of a proper cone in a complete real inner product space is a Chebyshev
set, since it is nonempty, closed, and convex. -/
@[expose] noncomputable def isChebyshev (K : ProperCone ℝ 𝓗) : IsChebyshev (K : Set 𝓗) :=
  isChebyshev_of_nonempty_isClosed_convex K.nonempty K.isClosed K.convex

/-- A point `p` is the projection of `x` onto a proper cone `K` exactly when `p` belongs
to `K`, the residual `x - p` is orthogonal to `p`, and the residual belongs to the inner
polar cone of `K`. -/
theorem eq_projectionPoint_iff_mem_and_polar (K : ProperCone ℝ 𝓗) {x p : 𝓗} :
    p = projectionPoint (K : Set 𝓗) K.isChebyshev x ↔
      p ∈ K ∧ ⟪x - p, p⟫_ℝ = 0 ∧ x - p ∈ (K : Set 𝓗)ᵒ⊖ := by
  have hbest : IsBestApproximation x (K : Set 𝓗) p ↔
      p ∈ K ∧ ⟪x - p, p⟫_ℝ = 0 ∧ x - p ∈ (K : Set 𝓗)ᵒ⊖ :=
    K.toPointedCone.isBestApproximation_iff_mem_and_polar
  rw [← hbest]
  exact ⟨fun hp => hp ▸ projectionPoint_isBestApproximation (K : Set 𝓗) K.isChebyshev x,
    eq_projectionPoint_of_isBestApproximation (K : Set 𝓗) K.isChebyshev⟩

/-- If `p` is the projection of `x` onto a proper cone `K`, then `p` belongs to `K`. -/
theorem mem_of_eq_projectionPoint (K : ProperCone ℝ 𝓗) {x p : 𝓗}
    (hp : p = projectionPoint (K : Set 𝓗) K.isChebyshev x) : p ∈ K :=
  hp ▸ projectionPoint_mem (K : Set 𝓗) K.isChebyshev x

/-- If `p` is the projection of `x` onto a proper cone, the residual `x - p` is orthogonal
to `p`. -/
theorem inner_sub_eq_zero_of_eq_projectionPoint (K : ProperCone ℝ 𝓗) {x p : 𝓗}
    (hp : p = projectionPoint (K : Set 𝓗) K.isChebyshev x) : ⟪x - p, p⟫_ℝ = 0 :=
  (K.eq_projectionPoint_iff_mem_and_polar.mp hp).2.1

/-- If `p` is the projection of `x` onto a proper cone `K`, the residual `x - p` belongs
to the inner polar cone of `K`. -/
theorem sub_mem_polarCone_of_eq_projectionPoint (K : ProperCone ℝ 𝓗) {x p : 𝓗}
    (hp : p = projectionPoint (K : Set 𝓗) K.isChebyshev x) :
    x - p ∈ (K : Set 𝓗)ᵒ⊖ :=
  (K.eq_projectionPoint_iff_mem_and_polar.mp hp).2.2

/-- A point `p` of a proper cone `K` is the projection of `x` onto `K` if the residual
`x - p` is orthogonal to `p` and belongs to the inner polar cone of `K`. -/
theorem eq_projectionPoint_of_mem_of_inner_eq_zero_of_sub_mem_polarCone
    (K : ProperCone ℝ 𝓗) {x p : 𝓗} (hp : p ∈ K) (horth : ⟪x - p, p⟫_ℝ = 0)
    (hpolar : x - p ∈ (K : Set 𝓗)ᵒ⊖) :
    p = projectionPoint (K : Set 𝓗) K.isChebyshev x :=
  K.eq_projectionPoint_iff_mem_and_polar.mpr ⟨hp, horth, hpolar⟩

/-- If `p` is the metric projection of `x` onto a proper cone, the inner product of `x`
with the residual `x - p` is the squared norm of the residual plus its inner product
with `p`. -/
private theorem projectionPoint_inner_decomposition (K : ProperCone ℝ 𝓗) (x : 𝓗) :
    let p := projectionPoint (K : Set 𝓗) (ProperCone.isChebyshev K) x
    ⟪x, x - p⟫_ℝ = ‖x - p‖ ^ 2 + ⟪p, x - p⟫_ℝ := by
  let p := projectionPoint (K : Set 𝓗) (ProperCone.isChebyshev K) x
  change ⟪x, x - p⟫_ℝ = ‖x - p‖ ^ 2 + ⟪p, x - p⟫_ℝ
  calc
    ⟪x, x - p⟫_ℝ = ⟪(x - p) + p, x - p⟫_ℝ := by rw [sub_add_cancel]
    _ = ⟪x - p, x - p⟫_ℝ + ⟪p, x - p⟫_ℝ := by rw [inner_add_left]
    _ = ‖x - p‖ ^ 2 + ⟪p, x - p⟫_ℝ := by rw [real_inner_self_eq_norm_sq]

/-- In a complete real inner product space, a point belongs to a proper cone if its
inner product with the residual from its metric projection onto the cone is nonpositive. -/
theorem mem_of_inner_sub_projectionPoint_nonpos (K : ProperCone ℝ 𝓗) (x : 𝓗)
    (hinner : ⟪x, x - projectionPoint (K : Set 𝓗) (ProperCone.isChebyshev K) x⟫_ℝ ≤ 0) :
    x ∈ K := by
  let p := projectionPoint (K : Set 𝓗) (ProperCone.isChebyshev K) x
  have hp : p ∈ K := K.mem_of_eq_projectionPoint (x := x) rfl
  have horth : ⟪p, x - p⟫_ℝ = 0 :=
    (real_inner_comm (x - p) p).trans (K.inner_sub_eq_zero_of_eq_projectionPoint rfl)
  have hdecomp : ⟪x, x - p⟫_ℝ = ‖x - p‖ ^ 2 + ⟪p, x - p⟫_ℝ :=
    projectionPoint_inner_decomposition K x
  rw [horth, add_zero] at hdecomp
  have hnorm_sq_le : ‖x - p‖ ^ 2 ≤ 0 := hdecomp ▸ hinner
  have hnorm_sq_eq : ‖x - p‖ ^ 2 = 0 := le_antisymm hnorm_sq_le (sq_nonneg ‖x - p‖)
  have hnorm_eq : ‖x - p‖ = 0 := sq_eq_zero_iff.mp hnorm_sq_eq
  have hx_eq_proj : x = p := sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq)
  exact hx_eq_proj.symm ▸ hp

/-- Every vector in a complete real inner product space is the sum of its nearest points
in a proper cone and in its negative polar cone. -/
theorem eq_projectionPoint_add_projectionPoint_polar (K : ProperCone ℝ 𝓗) (x : 𝓗) :
    x = projectionPoint (K : Set 𝓗) K.isChebyshev x +
      projectionPoint (ProperCone.innerDual (-(K : Set 𝓗)) : Set 𝓗)
        (ProperCone.innerDual (-(K : Set 𝓗))).isChebyshev x := by
  let L := ProperCone.innerDual (-(K : Set 𝓗))
  let p := projectionPoint (K : Set 𝓗) K.isChebyshev x
  let q := x - p
  change x = p + projectionPoint (L : Set 𝓗) L.isChebyshev x
  have hpolar : Set.polarCone (K : Set 𝓗) = (L : Set 𝓗) :=
    Set.polarCone_eq_innerDual_neg (K : Set 𝓗)
  obtain ⟨hp, hpq, hq⟩ := K.eq_projectionPoint_iff_mem_and_polar.mp
    (show p = projectionPoint (K : Set 𝓗) K.isChebyshev x from rfl)
  have hq_mem : q ∈ L := by
    rw [hpolar] at hq
    exact hq
  have hcancel : x - q = p := sub_sub_cancel x p
  have hp_bipolar : p ∈ Set.polarCone (L : Set 𝓗) := by
    rw [← hpolar]
    exact Set.subset_polarCone_polarCone (K : Set 𝓗) hp
  -- The residual satisfies the projection criterion for the negative polar cone.
  have hq_proj : q = projectionPoint (L : Set 𝓗) L.isChebyshev x :=
    L.eq_projectionPoint_iff_mem_and_polar.mpr <| by
      refine ⟨hq_mem, ?_, ?_⟩
      · rw [hcancel]
        exact (real_inner_comm q p).trans hpq
      · rw [hcancel]
        exact hp_bipolar
  rw [← hq_proj]
  rw [add_comm p q]
  exact (sub_add_cancel x p).symm

/-- The nearest points to a vector in a proper cone and in its negative polar cone
are orthogonal. -/
theorem inner_projectionPoint_polar_eq_zero (K : ProperCone ℝ 𝓗) (x : 𝓗) :
    ⟪projectionPoint (K : Set 𝓗) K.isChebyshev x,
      projectionPoint (ProperCone.innerDual (-(K : Set 𝓗)) : Set 𝓗)
        (ProperCone.innerDual (-(K : Set 𝓗))).isChebyshev x⟫_ℝ = 0 := by
  let p := projectionPoint (K : Set 𝓗) K.isChebyshev x
  let L := ProperCone.innerDual (-(K : Set 𝓗))
  let q := projectionPoint (L : Set 𝓗) L.isChebyshev x
  change ⟪p, q⟫_ℝ = 0
  have hsum : x = p + q := K.eq_projectionPoint_add_projectionPoint_polar x
  have hresidual : x - p = q := sub_eq_iff_eq_add.mpr (hsum.trans (add_comm p q))
  rw [real_inner_comm q p, ← hresidual]
  exact K.inner_sub_eq_zero_of_eq_projectionPoint
    (show p = projectionPoint (K : Set 𝓗) K.isChebyshev x from rfl)

/-- The squared norm of a vector is the sum of its squared distances to a proper cone
and to its negative polar cone. -/
theorem norm_sq_eq_infDist_sq_add_polar (K : ProperCone ℝ 𝓗) (x : 𝓗) :
    ‖x‖ ^ 2 = Metric.infDist x (K : Set 𝓗) ^ 2 +
      Metric.infDist x (ProperCone.innerDual (-(K : Set 𝓗)) : Set 𝓗) ^ 2 := by
  let L := ProperCone.innerDual (-(K : Set 𝓗))
  let p := projectionPoint (K : Set 𝓗) K.isChebyshev x
  let q := projectionPoint (L : Set 𝓗) L.isChebyshev x
  have hsum : x = p + q := K.eq_projectionPoint_add_projectionPoint_polar x
  have horth : ⟪p, q⟫_ℝ = 0 := K.inner_projectionPoint_polar_eq_zero x
  have hdist_K : Metric.infDist x (K : Set 𝓗) = ‖q‖ := by
    have hresidual : x - p = q := sub_eq_iff_eq_add.mpr (hsum.trans (add_comm p q))
    calc
      Metric.infDist x (K : Set 𝓗) = dist x p :=
        (projectionPoint_isBestApproximation (K : Set 𝓗) K.isChebyshev x).2.symm
      _ = ‖q‖ := by rw [dist_eq_norm, hresidual]
  have hdist_L : Metric.infDist x (L : Set 𝓗) = ‖p‖ := by
    have hresidual : x - q = p := sub_eq_iff_eq_add.mpr hsum
    calc
      Metric.infDist x (L : Set 𝓗) = dist x q :=
        (projectionPoint_isBestApproximation (L : Set 𝓗) L.isChebyshev x).2.symm
      _ = ‖p‖ := by rw [dist_eq_norm, hresidual]
  calc
    ‖x‖ ^ 2 = ‖p + q‖ ^ 2 := congrArg (fun v : 𝓗 => ‖v‖ ^ 2) hsum
    _ = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
      simpa only [pow_two] using
        (norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero p q).mpr horth
    _ = Metric.infDist x (K : Set 𝓗) ^ 2 + Metric.infDist x (L : Set 𝓗) ^ 2 := by
      rw [hdist_K, hdist_L, add_comm]

/-- If `x = y + z` with `y` in a proper cone and `z` in its negative polar, and both
summands differ from their respective projections of `x`, the cone projection has
strictly smaller norm than `y`. -/
theorem norm_projectionPoint_lt_norm_of_decomposition (K : ProperCone ℝ 𝓗)
    {x y z : 𝓗}
    (_hy : y ∈ (K : Set 𝓗) \ {projectionPoint (K : Set 𝓗) K.isChebyshev x})
    (hz : z ∈ (ProperCone.innerDual (-(K : Set 𝓗)) : Set 𝓗) \
      {projectionPoint (ProperCone.innerDual (-(K : Set 𝓗)) : Set 𝓗)
        (ProperCone.innerDual (-(K : Set 𝓗))).isChebyshev x})
    (hx : x = y + z) :
    ‖projectionPoint (K : Set 𝓗) K.isChebyshev x‖ < ‖y‖ := by
  let L := ProperCone.innerDual (-(K : Set 𝓗))
  let p := projectionPoint (K : Set 𝓗) K.isChebyshev x
  let q := projectionPoint (L : Set 𝓗) L.isChebyshev x
  change ‖p‖ < ‖y‖
  -- Compare the negative-polar projection with the competing point `z`.
  have hz_ne : z ≠ q := by
    simpa only [Set.mem_singleton_iff] using hz.2
  have hdist : dist x q < dist x z :=
    L.isChebyshev.dist_projectionPoint_lt_dist_of_mem_ne hz.1 hz_ne
  have hsum : x = p + q := K.eq_projectionPoint_add_projectionPoint_polar x
  have hx_sub_q : x - q = p := sub_eq_iff_eq_add.mpr hsum
  have hx_sub_z : x - z = y := sub_eq_iff_eq_add.mpr hx
  calc
    ‖p‖ = dist x q := by rw [dist_eq_norm, hx_sub_q]
    _ < dist x z := hdist
    _ = ‖y‖ := by rw [dist_eq_norm, hx_sub_z]

/-- If `x = y + z` with `y` in a proper cone and `z` in its negative polar, and both
summands differ from their respective projections of `x`, the negative-polar projection
has strictly smaller norm than `z`. -/
theorem norm_projectionPoint_polar_lt_norm_of_decomposition (K : ProperCone ℝ 𝓗)
    {x y z : 𝓗}
    (hy : y ∈ (K : Set 𝓗) \ {projectionPoint (K : Set 𝓗) K.isChebyshev x})
    (_hz : z ∈ (ProperCone.innerDual (-(K : Set 𝓗)) : Set 𝓗) \
      {projectionPoint (ProperCone.innerDual (-(K : Set 𝓗)) : Set 𝓗)
        (ProperCone.innerDual (-(K : Set 𝓗))).isChebyshev x})
    (hx : x = y + z) :
    ‖projectionPoint (ProperCone.innerDual (-(K : Set 𝓗)) : Set 𝓗)
        (ProperCone.innerDual (-(K : Set 𝓗))).isChebyshev x‖ < ‖z‖ := by
  let L := ProperCone.innerDual (-(K : Set 𝓗))
  let p := projectionPoint (K : Set 𝓗) K.isChebyshev x
  let q := projectionPoint (L : Set 𝓗) L.isChebyshev x
  change ‖q‖ < ‖z‖
  -- Compare the cone projection with the competing point `y`.
  have hy_ne : y ≠ p := by
    simpa only [Set.mem_singleton_iff] using hy.2
  have hdist : dist x p < dist x y :=
    K.isChebyshev.dist_projectionPoint_lt_dist_of_mem_ne hy.1 hy_ne
  have hsum : x = p + q := K.eq_projectionPoint_add_projectionPoint_polar x
  have hx_sub_p : x - p = q := sub_eq_iff_eq_add.mpr (hsum.trans (add_comm p q))
  have hx_sub_y : x - y = z := sub_eq_iff_eq_add.mpr (hx.trans (add_comm y z))
  calc
    ‖q‖ = dist x p := by rw [dist_eq_norm, hx_sub_p]
    _ < dist x y := hdist
    _ = ‖z‖ := by rw [dist_eq_norm, hx_sub_y]

/-- If `x = y + z` with `y` in a proper cone and `z` in its negative polar, and both
summands differ from their respective projections of `x`, their inner product is strictly
less than that of the two projections, which are orthogonal. -/
theorem inner_lt_inner_projectionPoint_polar_of_decomposition (K : ProperCone ℝ 𝓗)
    {x y z : 𝓗}
    (hy : y ∈ (K : Set 𝓗) \ {projectionPoint (K : Set 𝓗) K.isChebyshev x})
    (hz : z ∈ (ProperCone.innerDual (-(K : Set 𝓗)) : Set 𝓗) \
      {projectionPoint (ProperCone.innerDual (-(K : Set 𝓗)) : Set 𝓗)
        (ProperCone.innerDual (-(K : Set 𝓗))).isChebyshev x})
    (hx : x = y + z) :
    ⟪y, z⟫_ℝ < ⟪projectionPoint (K : Set 𝓗) K.isChebyshev x,
      projectionPoint (ProperCone.innerDual (-(K : Set 𝓗)) : Set 𝓗)
        (ProperCone.innerDual (-(K : Set 𝓗))).isChebyshev x⟫_ℝ := by
  let L := ProperCone.innerDual (-(K : Set 𝓗))
  let p := projectionPoint (K : Set 𝓗) K.isChebyshev x
  let q := projectionPoint (L : Set 𝓗) L.isChebyshev x
  change ⟪y, z⟫_ℝ < ⟪p, q⟫_ℝ
  have hPy_lt : ‖p‖ < ‖y‖ :=
    norm_projectionPoint_lt_norm_of_decomposition K hy hz hx
  have hQz_lt : ‖q‖ < ‖z‖ :=
    norm_projectionPoint_polar_lt_norm_of_decomposition K hy hz hx
  have hproj_inner_zero : ⟪p, q⟫_ℝ = 0 :=
    K.inner_projectionPoint_polar_eq_zero x
  have hnonpos : ⟪y, z⟫_ℝ ≤ 0 := by
    -- Membership in the negative polar gives the sign of the mixed term.
    exact (ProperCone.mem_innerDual_neg_iff.mp hz.1) y hy.1
  have hyz_ne : ⟪y, z⟫_ℝ ≠ 0 := by
    intro hyz_zero
    have hnorm_x_yz :
        ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
      -- The assumed orthogonality of `y` and `z` removes the mixed term in `‖y + z‖²`.
      calc
        ‖x‖ ^ 2 = ‖y + z‖ ^ 2 := by rw [hx]
        _ = ‖y‖ ^ 2 + 2 * ⟪y, z⟫_ℝ + ‖z‖ ^ 2 := by
          exact norm_add_sq_real y z
        _ = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
          simp only [hyz_zero, mul_zero, add_zero]
    have hnorm_x_proj : ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
      have hsum : x = p + q := K.eq_projectionPoint_add_projectionPoint_polar x
      -- The Moreau decomposition is orthogonal, so its mixed term also vanishes.
      calc
        ‖x‖ ^ 2 = ‖p + q‖ ^ 2 := congrArg (fun v : 𝓗 => ‖v‖ ^ 2) hsum
        _ = ‖p‖ ^ 2 + 2 * ⟪p, q⟫_ℝ + ‖q‖ ^ 2 := by
          exact norm_add_sq_real p q
        _ = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
          simp only [hproj_inner_zero, mul_zero, add_zero]
    have hPy_sq_lt : ‖p‖ ^ 2 < ‖y‖ ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg p) (norm_nonneg y)).2 hPy_lt
    have hQz_sq_lt : ‖q‖ ^ 2 < ‖z‖ ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg q) (norm_nonneg z)).2 hQz_lt
    -- The two norm comparisons contradict equality of the sums of squared norms.
    nlinarith [hnorm_x_yz, hnorm_x_proj, hPy_sq_lt, hQz_sq_lt]
  have hyz_lt_zero : ⟪y, z⟫_ℝ < 0 := by
    exact lt_of_le_of_ne hnonpos hyz_ne
  -- Replace the projection inner product by `0` and conclude.
  calc
    ⟪y, z⟫_ℝ < 0 := hyz_lt_zero
    _ = ⟪p, q⟫_ℝ := by
      rw [hproj_inner_zero]

/-- If `x = y + z` with `y` in a proper cone and `z` in its negative polar, and both
summands differ from their respective projections of `x`, the norm of the difference of
the projections is strictly less than `‖y - z‖`. -/
theorem norm_sub_projectionPoints_lt_norm_sub_of_decomposition (K : ProperCone ℝ 𝓗)
    {x y z : 𝓗}
    (hy : y ∈ (K : Set 𝓗) \ {projectionPoint (K : Set 𝓗) K.isChebyshev x})
    (hz : z ∈ (ProperCone.innerDual (-(K : Set 𝓗)) : Set 𝓗) \
      {projectionPoint (ProperCone.innerDual (-(K : Set 𝓗)) : Set 𝓗)
        (ProperCone.innerDual (-(K : Set 𝓗))).isChebyshev x})
    (hx : x = y + z) :
    ‖projectionPoint (K : Set 𝓗) K.isChebyshev x -
      projectionPoint (ProperCone.innerDual (-(K : Set 𝓗)) : Set 𝓗)
        (ProperCone.innerDual (-(K : Set 𝓗))).isChebyshev x‖ <
      ‖y - z‖ := by
  let L := ProperCone.innerDual (-(K : Set 𝓗))
  let p := projectionPoint (K : Set 𝓗) K.isChebyshev x
  let q := projectionPoint (L : Set 𝓗) L.isChebyshev x
  change ‖p - q‖ < ‖y - z‖
  have hPy_lt : ‖p‖ < ‖y‖ :=
    norm_projectionPoint_lt_norm_of_decomposition K hy hz hx
  have hQz_lt : ‖q‖ < ‖z‖ :=
    norm_projectionPoint_polar_lt_norm_of_decomposition K hy hz hx
  have hinner_lt : ⟪y, z⟫_ℝ < ⟪p, q⟫_ℝ :=
    inner_lt_inner_projectionPoint_polar_of_decomposition K hy hz hx
  have hsq_lt :
      ‖p - q‖ ^ 2 < ‖y - z‖ ^ 2 := by
    -- Compare the squared norms using the norm and inner-product inequalities.
    have hproj_sq :
        ‖p - q‖ ^ 2 = ‖p‖ ^ 2 - 2 * ⟪p, q⟫_ℝ + ‖q‖ ^ 2 := by
      exact norm_sub_sq_real p q
    have hyz_sq :
        ‖y - z‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, z⟫_ℝ + ‖z‖ ^ 2 := by
      exact norm_sub_sq_real y z
    have hPy_sq_lt : ‖p‖ ^ 2 < ‖y‖ ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg p) (norm_nonneg y)).2 hPy_lt
    have hQz_sq_lt : ‖q‖ ^ 2 < ‖z‖ ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg q) (norm_nonneg z)).2 hQz_lt
    nlinarith [hproj_sq, hyz_sq, hPy_sq_lt, hQz_sq_lt, hinner_lt]
  -- Pass from the strict inequality of squares back to the strict inequality of norms.
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg (y - z)) hsq_lt

end ProperCone
