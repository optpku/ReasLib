/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spherical caps in real inner product spaces
-/

open MeasureTheory
open scoped MeasureTheory RealInnerProductSpace

noncomputable section

universe u

namespace InnerProductSpace

section Ambient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The spherical cap on the unit sphere cut out by the inequality `α ≤ ⟪d, x⟫`. -/
@[expose] public def sphericalCap (d : E) (α : ℝ) : Set E :=
  Metric.sphere (0 : E) 1 ∩ {x | α ≤ ⟪d, x⟫}

/-- Membership in `sphericalCap d α` means lying on the unit sphere and satisfying
the cap inequality. -/
@[simp] public theorem mem_sphericalCap_iff {d x : E} {α : ℝ} :
    x ∈ sphericalCap d α ↔ x ∈ Metric.sphere (0 : E) 1 ∧ α ≤ ⟪d, x⟫ := by
  simp [sphericalCap]

/-- A point lies in the cap exactly when it has norm one and satisfies the cap inequality. -/
public theorem mem_sphericalCap_iff_norm {d x : E} {α : ℝ} :
    x ∈ sphericalCap d α ↔ ‖x‖ = 1 ∧ α ≤ ⟪d, x⟫ := by
  rw [mem_sphericalCap_iff, mem_sphere_zero_iff_norm]

end Ambient

section FiniteDimensional

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The square root of `1 - α^2`, the radial scale for a unit cap at threshold `α`. -/
private def sphericalCapScale (α : ℝ) : ℝ :=
  Real.sqrt (1 - α ^ 2)

/-- The scalar profile on the distinguished `d`-axis is the Euclidean
norm of the pair `(α, sphericalCapScale α * t)`, so it varies with Lipschitz constant
`‖sphericalCapScale α‖`. -/
private lemma sqrt_alpha_sq_add_mul_sq_lipschitz {α : ℝ} (hα_left : 0 ≤ α) (hα_right : α ≤ 1) :
    LipschitzWith (Real.toNNReal (sphericalCapScale α))
      (fun t : ℝ ↦ Real.sqrt (α ^ 2 + (1 - α ^ 2) * t ^ 2)) := by
  -- The scalar profile is the `L²`-norm of the pair `(α, sphericalCapScale α * t)`.
  have h_scale_nonneg : 0 ≤ sphericalCapScale α := Real.sqrt_nonneg _
  have h_scale_sq : sphericalCapScale α ^ 2 = 1 - α ^ 2 := by
    rw [sphericalCapScale, Real.sq_sqrt]
    nlinarith [sq_nonneg α, hα_left, hα_right]
  have h_pair_norm :
      ∀ t : ℝ,
        ‖WithLp.toLp 2 ((α, sphericalCapScale α * t) : ℝ × ℝ)‖ =
          Real.sqrt (α ^ 2 + (1 - α ^ 2) * t ^ 2) := by
    intro t
    have h_arg_nonneg : 0 ≤ α ^ 2 + (1 - α ^ 2) * t ^ 2 := by
      rw [← h_scale_sq]
      positivity
    refine sq_eq_sq₀ ?_ (Real.sqrt_nonneg _) |>.mp ?_
    · positivity
    · rw [sq, Real.sq_sqrt]
      ·
        have h_abs_sq :
            |sphericalCapScale α| * |t| * (|sphericalCapScale α| * |t|) =
              (1 - α * α) * (t * t) := by
          rw [abs_of_nonneg h_scale_nonneg]
          nlinarith [sq_abs t, h_scale_sq]
        have h_sq :=
          WithLp.prod_norm_sq_eq_of_L2
            (WithLp.toLp 2 ((α, sphericalCapScale α * t) : ℝ × ℝ))
        simpa [sq, h_abs_sq] using h_sq
      · exact h_arg_nonneg
  have h_axis_norm :
      ∀ t : ℝ, ‖WithLp.toLp 2 ((0, sphericalCapScale α * t) : ℝ × ℝ)‖ = sphericalCapScale α * |t| := by
    intro t
    refine sq_eq_sq₀ ?_ (by positivity) |>.mp ?_
    · positivity
    ·
      have h_abs_sq :
          |sphericalCapScale α| * |t| * (|sphericalCapScale α| * |t|) =
            (sphericalCapScale α * |t|) ^ 2 := by
        rw [abs_of_nonneg h_scale_nonneg]
        ring
      have h_sq :=
        WithLp.prod_norm_sq_eq_of_L2
          (WithLp.toLp 2 ((0, sphericalCapScale α * t) : ℝ × ℝ))
      simpa [sq, h_abs_sq] using h_sq
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  rw [Real.dist_eq]
  calc
    |Real.sqrt (α ^ 2 + (1 - α ^ 2) * x ^ 2) - Real.sqrt (α ^ 2 + (1 - α ^ 2) * y ^ 2)| =
        |‖WithLp.toLp 2 ((α, sphericalCapScale α * x) : ℝ × ℝ)‖ -
          ‖WithLp.toLp 2 ((α, sphericalCapScale α * y) : ℝ × ℝ)‖| := by
          rw [h_pair_norm x, h_pair_norm y]
    _ ≤ ‖WithLp.toLp 2 ((α, sphericalCapScale α * x) : ℝ × ℝ) -
          WithLp.toLp 2 ((α, sphericalCapScale α * y) : ℝ × ℝ)‖ :=
        abs_norm_sub_norm_le _ _
    _ = ‖WithLp.toLp 2 ((0, sphericalCapScale α * (x - y)) : ℝ × ℝ)‖ := by
        have h_pair :
            (((α, sphericalCapScale α * x) : ℝ × ℝ) -
                ((α, sphericalCapScale α * y) : ℝ × ℝ)) =
              (0, sphericalCapScale α * (x - y)) := by
          refine Prod.ext ?_ ?_
          · simp
          · simp [sub_eq_add_neg]
            ring
        have h_toLp :
            WithLp.toLp 2 ((α, sphericalCapScale α * x) : ℝ × ℝ) -
                WithLp.toLp 2 ((α, sphericalCapScale α * y) : ℝ × ℝ) =
              WithLp.toLp 2
                ((((α, sphericalCapScale α * x) : ℝ × ℝ) -
                  ((α, sphericalCapScale α * y) : ℝ × ℝ))) := by
          rfl
        rw [h_toLp, h_pair]
    _ = sphericalCapScale α * dist x y := by
        rw [h_axis_norm (x - y), Real.dist_eq]
    _ = ↑(Real.toNNReal (sphericalCapScale α)) * dist x y := by
        simpa [Real.toNNReal_of_nonneg h_scale_nonneg]

/-- The singleton direction `d` and its orthogonal complement split
the norm square of every vector. -/
private lemma inner_sq_add_norm_sq_orthogonalComplement_starProjection
    {d x : E} (hd : ‖d‖ = 1) :
    ⟪d, x⟫ ^ 2 + ‖((ℝ ∙ d)ᗮ).starProjection x‖ ^ 2 = ‖x‖ ^ 2 := by
  -- The span of a unit vector and its orthogonal complement give the `t^2 + ‖y‖^2`
  -- decomposition.
  have hsplit := Submodule.norm_sq_eq_add_norm_sq_starProjection x (ℝ ∙ d)
  have hproj : ‖(ℝ ∙ d).starProjection x‖ ^ 2 = ⟪d, x⟫ ^ 2 := by
    rw [Submodule.starProjection_unit_singleton ℝ hd x, norm_smul, hd, mul_one, Real.norm_eq_abs,
      sq_abs]
  rw [hproj] at hsplit
  linarith

/-- The hemisphere-to-cap contraction rescales the orthogonal
component by `√(1 - α^2)` and then reconstructs the `d`-component on the sphere. -/
private def sphericalCapContract (d : E) (α : ℝ) : E → E :=
  fun x ↦
    sphericalCapScale α • ((ℝ ∙ d)ᗮ).starProjection x +
      Real.sqrt (α ^ 2 + (1 - α ^ 2) * ⟪d, x⟫ ^ 2) • d

/-- The contraction is globally `√(1 - α^2)`-Lipschitz because it
acts orthogonally on the `d` and `dᗮ` coordinates. -/
private lemma sphericalCapContract_lipschitz {d : E} (hd : ‖d‖ = 1) {α : ℝ}
    (hα_left : 0 ≤ α) (hα_right : α ≤ 1) :
    LipschitzWith (Real.toNNReal (sphericalCapScale α)) (sphericalCapContract d α) := by
  -- Split the map into orthogonal components along the axis and its complement.
  let A : E → E := fun z ↦ sphericalCapScale α • ((ℝ ∙ d)ᗮ).starProjection z
  let B : E → E := fun z ↦ Real.sqrt (α ^ 2 + (1 - α ^ 2) * ⟪d, z⟫ ^ 2) • d
  have hg := sqrt_alpha_sq_add_mul_sq_lipschitz hα_left hα_right
  have h_scale_nonneg : 0 ≤ sphericalCapScale α := Real.sqrt_nonneg _
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have h_diff :
      sphericalCapContract d α x - sphericalCapContract d α y = (A x - A y) + (B x - B y) := by
    -- Rewriting the difference into the two orthogonal coordinate directions isolates the
    -- contraction estimate.
    simp [A, B, sphericalCapContract, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hA_mem : A x - A y ∈ (ℝ ∙ d)ᗮ := by
    refine Submodule.sub_mem _ ?_ ?_
    · exact Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
    · exact Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
  have hB_mem : B x - B y ∈ ℝ ∙ d := by
    refine Submodule.sub_mem _ ?_ ?_
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self d)
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self d)
  have h_inner' : ⟪B x - B y, A x - A y⟫ = 0 := hA_mem _ hB_mem
  have h_inner : ⟪A x - A y, B x - B y⟫ = 0 := by
    rwa [inner_eq_zero_symm] at h_inner'
  have h_sq :
      ‖(A x - A y) + (B x - B y)‖ ^ 2 = ‖A x - A y‖ ^ 2 + ‖B x - B y‖ ^ 2 := by
    -- Orthogonality lets the output norm square split exactly into the two coordinate squares.
    simpa [sq] using
      (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (A x - A y) (B x - B y) h_inner)
  have hA_sub : A x - A y = sphericalCapScale α • ((ℝ ∙ d)ᗮ).starProjection (x - y) := by
    calc
      A x - A y = sphericalCapScale α •
          (((ℝ ∙ d)ᗮ).starProjection x - ((ℝ ∙ d)ᗮ).starProjection y) := by
            simp [A, smul_sub]
      _ = sphericalCapScale α • ((ℝ ∙ d)ᗮ).starProjection (x - y) := by
        rw [((((ℝ ∙ d)ᗮ).starProjection.map_sub x y).symm)]
  have hA_sq :
      ‖A x - A y‖ ^ 2 = sphericalCapScale α ^ 2 * ‖((ℝ ∙ d)ᗮ).starProjection (x - y)‖ ^ 2 := by
    rw [hA_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg h_scale_nonneg]
    ring
  have hB_eq :
      B x - B y =
        (Real.sqrt (α ^ 2 + (1 - α ^ 2) * ⟪d, x⟫ ^ 2) -
          Real.sqrt (α ^ 2 + (1 - α ^ 2) * ⟪d, y⟫ ^ 2)) • d := by
    -- The `d`-component is a scalar difference times the fixed unit vector `d`.
    simp [B]
    rw [← sub_smul]
  have hB_norm_le : ‖B x - B y‖ ≤ sphericalCapScale α * |⟪d, x - y⟫| := by
    have h_dist := hg.dist_le_mul ⟪d, x⟫ ⟪d, y⟫
    have h_inner_sub : ⟪d, x⟫ - ⟪d, y⟫ = ⟪d, x - y⟫ := by
      rw [inner_sub_right]
    rw [hB_eq, norm_smul, hd, mul_one, Real.norm_eq_abs]
    rw [Real.dist_eq] at h_dist
    exact le_trans h_dist (by simpa [h_inner_sub, Real.dist_eq, abs_mul, h_scale_nonneg])
  have hB_sq_le : ‖B x - B y‖ ^ 2 ≤ sphericalCapScale α ^ 2 * ⟪d, x - y⟫ ^ 2 := by
    calc
      ‖B x - B y‖ ^ 2 ≤ (sphericalCapScale α * |⟪d, x - y⟫|) ^ 2 := by
        gcongr
      _ = sphericalCapScale α ^ 2 * ⟪d, x - y⟫ ^ 2 := by
        nlinarith [sq_abs ⟪d, x - y⟫]
  have hsum_sq : ‖(A x - A y) + (B x - B y)‖ ^ 2 ≤ sphericalCapScale α ^ 2 * ‖x - y‖ ^ 2 := by
    rw [h_sq, hA_sq]
    have hsplit_xy :=
      inner_sq_add_norm_sq_orthogonalComplement_starProjection (d := d) (x := x - y) hd
    nlinarith [hB_sq_le, hsplit_xy]
  have h_final_sq :
      ‖sphericalCapContract d α x - sphericalCapContract d α y‖ ^ 2 ≤
        (sphericalCapScale α * ‖x - y‖) ^ 2 := by
    rw [h_diff]
    have h_rhs_sq : sphericalCapScale α ^ 2 * ‖x - y‖ ^ 2 =
        (sphericalCapScale α * ‖x - y‖) ^ 2 := by
      ring
    rwa [h_rhs_sq] at hsum_sq
  have h_final :
      ‖sphericalCapContract d α x - sphericalCapContract d α y‖ ≤
        sphericalCapScale α * ‖x - y‖ := by
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h_final_sq
  simpa [Real.toNNReal_of_nonneg h_scale_nonneg] using h_final

/-- The unit cap at level `1` contains only the distinguished
direction. -/
private lemma eq_direction_of_mem_sphericalCap_one {d z : E} (hd : ‖d‖ = 1)
    (hz : z ∈ sphericalCap d 1) : z = d := by
  rcases (mem_sphericalCap_iff_norm.mp hz) with ⟨hz_norm, hz_inner⟩
  have h_inner_le : ⟪d, z⟫ ≤ 1 := by
    calc
      ⟪d, z⟫ ≤ ‖d‖ * ‖z‖ := real_inner_le_norm _ _
      _ = 1 := by rw [hd, hz_norm, one_mul]
  have h_inner_eq : ⟪d, z⟫ = 1 := le_antisymm h_inner_le hz_inner
  have hsplit :=
    inner_sq_add_norm_sq_orthogonalComplement_starProjection (d := d) (x := z) hd
  have horth_norm_zero : ‖((ℝ ∙ d)ᗮ).starProjection z‖ = 0 := by
    -- The cap inequality at level `1` forces the orthogonal component to vanish.
    nlinarith [hsplit, hz_norm, h_inner_eq]
  have horth_zero : ((ℝ ∙ d)ᗮ).starProjection z = 0 := by
    exact norm_eq_zero.mp horth_norm_zero
  -- Reconstructing `z` from its span and orthogonal parts shows that only `d` remains.
  calc
    z = (ℝ ∙ d).starProjection z + ((ℝ ∙ d)ᗮ).starProjection z := by
      simpa using (Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ d) z).symm
    _ = (⟪d, z⟫ : ℝ) • d + 0 := by
      rw [Submodule.starProjection_unit_singleton ℝ hd z, horth_zero]
    _ = d := by simp [h_inner_eq]

/-- The orthogonal component of a point in the cap has squared norm at
most the cap radius squared. -/
private lemma norm_sq_orthogonalComplement_starProjection_le_cap_radius_sq {d z : E}
    (hd : ‖d‖ = 1) {α : ℝ} (hα_left : 0 ≤ α) (hz : z ∈ sphericalCap d α) :
    ‖((ℝ ∙ d)ᗮ).starProjection z‖ ^ 2 ≤ 1 - α ^ 2 := by
  rcases (mem_sphericalCap_iff_norm.mp hz) with ⟨hz_norm, hz_inner⟩
  have h_inner_nonneg : 0 ≤ ⟪d, z⟫ := le_trans hα_left hz_inner
  have hsplit :=
    inner_sq_add_norm_sq_orthogonalComplement_starProjection (d := d) (x := z) hd
  nlinarith [hsplit, hz_norm, hz_inner, h_inner_nonneg]

/-- The strict-branch inverse candidate is the rescaled orthogonal
projection plus the positive `d`-axis coordinate needed to return to the unit sphere. -/
private def sphericalCapContractPreimageCandidate (d z : E) (α : ℝ) : E :=
  let c := sphericalCapScale α
  let u := ((ℝ ∙ d)ᗮ).starProjection z
  c⁻¹ • u + Real.sqrt (1 - ‖c⁻¹ • u‖ ^ 2) • d

/-- The explicit strict-branch candidate lies in the hemisphere. -/
private lemma candidate_preimage_mem_sphericalCap_zero {d z : E} (hd : ‖d‖ = 1) {α : ℝ}
    (hα_left : 0 ≤ α) (hα_right : α < 1) (hz : z ∈ sphericalCap d α) :
    sphericalCapContractPreimageCandidate d z α ∈ sphericalCap d 0 := by
  set c : ℝ := sphericalCapScale α with hc
  set u : E := ((ℝ ∙ d)ᗮ).starProjection z with hu
  set s : ℝ := Real.sqrt (1 - ‖c⁻¹ • u‖ ^ 2) with hs
  have hc_sq_pos : 0 < 1 - α ^ 2 := by
    nlinarith [sq_nonneg α, hα_left, hα_right]
  have hc_pos : 0 < c := by
    rw [hc, sphericalCapScale]
    exact Real.sqrt_pos.mpr hc_sq_pos
  have hc_sq : c ^ 2 = 1 - α ^ 2 := by
    rw [hc, sphericalCapScale, Real.sq_sqrt]
    nlinarith [sq_nonneg α, hα_left, hα_right.le]
  have hu_mem : u ∈ (ℝ ∙ d)ᗮ := by
    rw [hu]
    exact Submodule.starProjection_apply_mem _ _
  have hu_sq_le : ‖u‖ ^ 2 ≤ c ^ 2 := by
    simpa [hu, hc_sq] using
      norm_sq_orthogonalComplement_starProjection_le_cap_radius_sq
        (d := d) (z := z) hd hα_left hz
  have hu_le_c : ‖u‖ ≤ c := by
    exact (sq_le_sq₀ (norm_nonneg _) (le_of_lt hc_pos)).mp hu_sq_le
  have hscaled_norm_le : ‖c⁻¹ • u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos)]
    have hmul := mul_le_mul_of_nonneg_left hu_le_c (inv_nonneg.mpr hc_pos.le)
    simpa [inv_mul_cancel₀ hc_pos.ne'] using hmul
  have hscaled_sq_le : ‖c⁻¹ • u‖ ^ 2 ≤ 1 := by
    nlinarith [hscaled_norm_le, norm_nonneg (c⁻¹ • u)]
  have hs_sq : s ^ 2 = 1 - ‖c⁻¹ • u‖ ^ 2 := by
    rw [hs, Real.sq_sqrt]
    linarith
  have hscaled_mem : c⁻¹ • u ∈ (ℝ ∙ d)ᗮ := by
    exact Submodule.smul_mem _ _ hu_mem
  have hd_mem_double : d ∈ ((ℝ ∙ d)ᗮ)ᗮ := by
    exact (ℝ ∙ d).le_orthogonal_orthogonal (Submodule.mem_span_singleton_self d)
  have h_inner_zero : ⟪c⁻¹ • u, s • d⟫ = 0 := by
    rw [inner_smul_right, Submodule.inner_left_of_mem_orthogonal
      (Submodule.mem_span_singleton_self d) hscaled_mem, mul_zero]
  have hnorm_sq : ‖c⁻¹ • u + s • d‖ ^ 2 = 1 := by
    calc
      ‖c⁻¹ • u + s • d‖ ^ 2 = ‖c⁻¹ • u‖ ^ 2 + ‖s • d‖ ^ 2 := by
        simpa [sq] using
          (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
            (c⁻¹ • u) (s • d) h_inner_zero)
      _ = ‖c⁻¹ • u‖ ^ 2 + s ^ 2 := by
        have hnorm_sd_sq : ‖s • d‖ ^ 2 = s ^ 2 := by
          rw [norm_smul, hd, mul_one, Real.norm_eq_abs, sq_abs]
        rw [hnorm_sd_sq]
      _ = 1 := by
        nlinarith
  have hnorm : ‖c⁻¹ • u + s • d‖ = 1 := by
    nlinarith [hnorm_sq, norm_nonneg (c⁻¹ • u + s • d)]
  have hinner_nonneg : 0 ≤ ⟪d, c⁻¹ • u + s • d⟫ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_span_singleton_self d) hu_mem, mul_zero, zero_add, real_inner_self_eq_norm_sq,
      hd]
    have hs_nonneg : 0 ≤ s := by
      rw [hs]
      exact Real.sqrt_nonneg _
    nlinarith
  -- The candidate sits on the unit sphere and keeps a nonnegative `d`-coordinate.
  rw [mem_sphericalCap_iff_norm]
  constructor
  · simpa [sphericalCapContractPreimageCandidate, hc, hu, hs] using hnorm
  · simpa [sphericalCapContractPreimageCandidate, hc, hu, hs] using hinner_nonneg

/-- The strict-branch candidate maps back to the original cap point
under the contraction. -/
private lemma sphericalCapContract_candidate_preimage {d z : E} (hd : ‖d‖ = 1) {α : ℝ}
    (hα_left : 0 ≤ α) (hα_right : α < 1) (hz : z ∈ sphericalCap d α) :
    sphericalCapContract d α (sphericalCapContractPreimageCandidate d z α) = z := by
  set c : ℝ := sphericalCapScale α with hc
  set u : E := ((ℝ ∙ d)ᗮ).starProjection z with hu
  set s : ℝ := Real.sqrt (1 - ‖c⁻¹ • u‖ ^ 2) with hs
  have hc_sq_pos : 0 < 1 - α ^ 2 := by
    nlinarith [sq_nonneg α, hα_left, hα_right]
  have hc_pos : 0 < c := by
    rw [hc, sphericalCapScale]
    exact Real.sqrt_pos.mpr hc_sq_pos
  have hc_sq : c ^ 2 = 1 - α ^ 2 := by
    rw [hc, sphericalCapScale, Real.sq_sqrt]
    nlinarith [sq_nonneg α, hα_left, hα_right.le]
  rcases (mem_sphericalCap_iff_norm.mp hz) with ⟨hz_norm, hz_inner⟩
  have hz_inner_nonneg : 0 ≤ ⟪d, z⟫ := le_trans hα_left hz_inner
  have hu_mem : u ∈ (ℝ ∙ d)ᗮ := by
    rw [hu]
    exact Submodule.starProjection_apply_mem _ _
  have hu_sq_eq : ‖u‖ ^ 2 = 1 - ⟪d, z⟫ ^ 2 := by
    have hsplit :=
      inner_sq_add_norm_sq_orthogonalComplement_starProjection (d := d) (x := z) hd
    nlinarith [hsplit, hz_norm]
  have hscaled_sq_eq : ‖c⁻¹ • u‖ ^ 2 = (c⁻¹) ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos)]
    ring
  have hs_sq : s ^ 2 = 1 - ‖c⁻¹ • u‖ ^ 2 := by
    rw [hs, Real.sq_sqrt]
    have hu_sq_le : ‖u‖ ^ 2 ≤ c ^ 2 := by
      simpa [hu, hc_sq] using
        norm_sq_orthogonalComplement_starProjection_le_cap_radius_sq
          (d := d) (z := z) hd hα_left hz
    have hu_le_c : ‖u‖ ≤ c := by
      exact (sq_le_sq₀ (norm_nonneg _) (le_of_lt hc_pos)).mp hu_sq_le
    have hscaled_norm_le : ‖c⁻¹ • u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos)]
      have hmul := mul_le_mul_of_nonneg_left hu_le_c (inv_nonneg.mpr hc_pos.le)
      simpa [inv_mul_cancel₀ hc_pos.ne'] using hmul
    nlinarith [hscaled_norm_le, norm_nonneg (c⁻¹ • u)]
  have hscaled_mem : c⁻¹ • u ∈ (ℝ ∙ d)ᗮ := by
    exact Submodule.smul_mem _ _ hu_mem
  have hd_mem_double : d ∈ ((ℝ ∙ d)ᗮ)ᗮ := by
    exact (ℝ ∙ d).le_orthogonal_orthogonal (Submodule.mem_span_singleton_self d)
  have hproj_candidate :
      ((ℝ ∙ d)ᗮ).starProjection (c⁻¹ • u + s • d) = c⁻¹ • u := by
    refine Submodule.eq_starProjection_of_mem_orthogonal' ?_ ?_ rfl
    · exact hscaled_mem
    · exact Submodule.smul_mem _ _ hd_mem_double
  have hinner_candidate : ⟪d, c⁻¹ • u + s • d⟫ = s := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_span_singleton_self d) hu_mem, mul_zero, zero_add, real_inner_self_eq_norm_sq,
      hd]
    ring
  have hscaled_mul : (1 - α ^ 2) * ‖c⁻¹ • u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [hscaled_sq_eq, ← hc_sq]
    field_simp [hc_pos.ne']
  have haxis_sq : α ^ 2 + (1 - α ^ 2) * s ^ 2 = ⟪d, z⟫ ^ 2 := by
    nlinarith [hs_sq, hu_sq_eq, hscaled_mul]
  have haxis : Real.sqrt (α ^ 2 + (1 - α ^ 2) * s ^ 2) = ⟪d, z⟫ := by
    have harg_nonneg : 0 ≤ α ^ 2 + (1 - α ^ 2) * s ^ 2 := by
      rw [haxis_sq]
      exact sq_nonneg ⟪d, z⟫
    refine sq_eq_sq₀ (Real.sqrt_nonneg _) hz_inner_nonneg |>.mp ?_
    rw [Real.sq_sqrt harg_nonneg]
    exact haxis_sq
  -- Reconstruct the cap point from its orthogonal component and its `d`-coordinate.
  calc
    sphericalCapContract d α (sphericalCapContractPreimageCandidate d z α) =
        sphericalCapContract d α (c⁻¹ • u + s • d) := by
          simp [sphericalCapContractPreimageCandidate, hc, hu, hs]
    _ = c • ((ℝ ∙ d)ᗮ).starProjection (c⁻¹ • u + s • d) +
          Real.sqrt (α ^ 2 + (1 - α ^ 2) * ⟪d, c⁻¹ • u + s • d⟫ ^ 2) • d := by
            rfl
    _ = c • (c⁻¹ • u) + Real.sqrt (α ^ 2 + (1 - α ^ 2) * s ^ 2) • d := by
          rw [hproj_candidate, hinner_candidate]
    _ = u + Real.sqrt (α ^ 2 + (1 - α ^ 2) * s ^ 2) • d := by
          rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
    _ = u + ⟪d, z⟫ • d := by rw [haxis]
    _ = z := by
          simpa [hu, Submodule.starProjection_unit_singleton ℝ hd z, add_comm, add_left_comm,
            add_assoc] using
            (Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ d) z)

/-- For `α < 1`, every cap point has an explicit preimage in the
hemisphere under the contraction map. -/
private lemma sphericalCapContract_preimage_of_mem {d z : E} (hd : ‖d‖ = 1) {α : ℝ}
    (hα_left : 0 ≤ α) (hα_right : α < 1) (hz : z ∈ sphericalCap d α) :
    ∃ x ∈ sphericalCap d 0, sphericalCapContract d α x = z := by
  refine ⟨sphericalCapContractPreimageCandidate d z α, ?_, ?_⟩
  · exact candidate_preimage_mem_sphericalCap_zero (d := d) (z := z) hd hα_left hα_right hz
  · exact sphericalCapContract_candidate_preimage (d := d) (z := z) hd hα_left hα_right hz

/-- Every cap point lies in the image of the hemisphere under the
contraction map. -/
private lemma sphericalCap_subset_contract_image_hemisphere {d : E} (hd : ‖d‖ = 1) {α : ℝ}
    (hα_left : 0 ≤ α) (hα_right : α ≤ 1) :
    sphericalCap d α ⊆ sphericalCapContract d α '' sphericalCap d 0 := by
  intro z hz
  rcases eq_or_lt_of_le hα_right with hα_eq | hα_lt
  · subst hα_eq
    refine ⟨d, ?_, ?_⟩
    · rw [mem_sphericalCap_iff_norm]
      refine ⟨hd, ?_⟩
      rw [real_inner_self_eq_norm_sq, hd]
      positivity
    · -- At the endpoint `α = 1`, the cap collapses to the single point `d`.
      rw [eq_direction_of_mem_sphericalCap_one (d := d) (z := z) hd hz]
      simp [sphericalCapContract, sphericalCapScale, hd, Submodule.starProjection_orthogonalComplement_singleton_eq_zero]
  · rcases sphericalCapContract_preimage_of_mem (d := d) (z := z) hd hα_left hα_lt hz with
      ⟨x, hx, hcontract⟩
    exact ⟨x, hx, hcontract⟩

/-- The ENNReal Lipschitz factor `√(1 - α²)` is exactly the surface
measure exponent `(1 - α²)^(((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2)`. -/
private lemma sphericalCapScale_ennreal_rpow {α : ℝ} (hα_left : 0 ≤ α) (hα_right : α ≤ 1) :
    ((Real.toNNReal (sphericalCapScale α) : ENNReal) ^ (Module.finrank ℝ E - 1)) =
      ENNReal.ofReal (Real.rpow (1 - α ^ 2) (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2)) := by
  have hbase_nonneg : 0 ≤ 1 - α ^ 2 := by
    nlinarith [sq_nonneg α, hα_left, hα_right]
  calc
    ((Real.toNNReal (sphericalCapScale α) : ENNReal) ^ (Module.finrank ℝ E - 1)) =
        ENNReal.ofReal (sphericalCapScale α) ^ (Module.finrank ℝ E - 1) := by
          have hcoerce :
              ((Real.toNNReal (sphericalCapScale α) : ENNReal)) =
                ENNReal.ofReal (sphericalCapScale α) := by
            exact ENNReal.ofNNReal_toNNReal _
          rw [hcoerce]
    _ = ENNReal.ofReal ((sphericalCapScale α) ^ (Module.finrank ℝ E - 1)) := by
          symm
          exact ENNReal.ofReal_pow (Real.sqrt_nonneg _) _
    _ = ENNReal.ofReal (Real.rpow (1 - α ^ 2) (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2)) := by
          congr 1
          rw [sphericalCapScale, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
            ← Real.rpow_mul hbase_nonneg]
          have hexp : (1 / 2 : ℝ) * ↑(Module.finrank ℝ E - 1) = ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2 := by
            change (1 / 2 : ℝ) * ↑(Module.finrank ℝ E - 1) = ↑(Module.finrank ℝ E - 1) / 2
            ring
          rw [hexp]
          change Real.rpow (1 - α ^ 2) (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2) =
            Real.rpow (1 - α ^ 2) (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2)
          rfl

/-- For a unit direction `d` and threshold `α ∈ [0, 1]`, the Euclidean Hausdorff measure
of the unit spherical cap is at most that of the corresponding hemisphere times
`(1 - α ^ 2) ^ (k / 2)`, where `k` is the ambient real dimension minus one. -/
public theorem euclideanHausdorffMeasure_sphericalCap_le
    {d : E} (hd : ‖d‖ = 1) {α : ℝ} (hα_left : 0 ≤ α) (hα_right : α ≤ 1) :
    μHE[Module.finrank ℝ E - 1] (sphericalCap d α) ≤
      μHE[Module.finrank ℝ E - 1] (sphericalCap d 0) *
        ENNReal.ofReal (Real.rpow (1 - α ^ 2) (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2)) := by
  have himage_h :
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (sphericalCapContract d α '' sphericalCap d 0) ≤
        ((Real.toNNReal (sphericalCapScale α) : ENNReal) ^ (Module.finrank ℝ E - 1)) *
          μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (sphericalCap d 0) := by
    -- The contraction controls the cap measure through the standard Hausdorff image estimate.
    simpa [mul_comm] using
      (sphericalCapContract_lipschitz (d := d) hd hα_left hα_right).hausdorffMeasure_image_le
        (d := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) (by positivity) (s := sphericalCap d 0)
  have hcap_h :
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (sphericalCap d α) ≤
        ((Real.toNNReal (sphericalCapScale α) : ENNReal) ^ (Module.finrank ℝ E - 1)) *
          μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (sphericalCap d 0) := by
    -- The cap sits inside the image of the hemisphere, so monotonicity reduces to the image bound.
    exact le_trans
      (measure_mono
        (sphericalCap_subset_contract_image_hemisphere (d := d) hd hα_left hα_right))
      himage_h
  have hcap_h' :
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (sphericalCap d α) ≤
        μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (sphericalCap d 0) *
          ENNReal.ofReal (Real.rpow (1 - α ^ 2) (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2)) := by
    rw [sphericalCapScale_ennreal_rpow hα_left hα_right] at hcap_h
    simpa [mul_comm, mul_left_comm, mul_assoc] using hcap_h
  -- Rewriting `μHE` back to its scaled Hausdorff form leaves exactly the contraction factor.
  simp_rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
  rw [ENNReal.smul_def, smul_eq_mul]
  rw [ENNReal.smul_def, smul_eq_mul]
  calc
    _ ≤ _ * (μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (sphericalCap d 0) *
          ENNReal.ofReal (Real.rpow (1 - α ^ 2) (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2))) := by
            exact mul_le_mul_right hcap_h' _
    _ = _ := by ac_rfl

end FiniteDimensional

end InnerProductSpace
