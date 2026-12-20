/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.LeastSquares
public import ReasLib.Analysis.InnerProductSpace.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Least squares in inner product spaces

A least-squares solution for a continuous linear map has residual orthogonal to
its range. When the adjoint is available this is equivalent to the normal
equation. If a solution exists, all solutions form an affine translate of the
kernel, and any minimum-norm solution lies in the orthogonal complement of the
kernel.

For a map with closed range between Hilbert spaces, the orthogonal projection of
the data onto the range gives the common image of the least-squares solutions and
ensures that a solution exists.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 3.
* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapters 2 and 5.
-/

public section

universe u v w

namespace ContinuousLinearMap

variable {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}

variable [RCLike 𝕜]
section

variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- A least-squares solution realizes the best-approximation value in
`K.range`. -/
private theorem residualNorm_eq_iInf_range
    (K : H₁ →L[𝕜] H₂) (g : H₂) {f_ls : H₁}
    (hls : K.IsLeastSquaresSolution g f_ls) :
    ‖g - K f_ls‖ = ⨅ s : K.range, ‖g - s‖ := by
  rw [K.isLeastSquaresSolution_iff] at hls
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun s ↦ ?_
    rcases s with ⟨s, ⟨h, rfl⟩⟩
    simpa [norm_sub_rev] using hls h
  · have hbdd : BddBelow (Set.range fun s : K.range ↦ ‖g - s‖) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact norm_nonneg _
    exact ciInf_le hbdd ⟨K f_ls, ⟨f_ls, rfl⟩⟩

/-- The residual of a least-squares solution is orthogonal to
`K.range`. -/
private theorem residual_mem_range_orthogonal
    (K : H₁ →L[𝕜] H₂) (g : H₂) {f_ls : H₁}
    (hls : K.IsLeastSquaresSolution g f_ls) :
    g - K f_ls ∈ K.rangeᗮ := by
  rw [Submodule.mem_orthogonal']
  intro y hy
  have hf_ls_range : K f_ls ∈ K.range := ⟨f_ls, rfl⟩
  exact
    ((K.range.norm_eq_iInf_iff_inner_eq_zero hf_ls_range).1
      (K.residualNorm_eq_iInf_range g hls)) y hy

/-- A least-squares solution is characterized by orthogonality of its
residual to `K.range`. -/
theorem isLeastSquaresSolution_iff_residual_mem_rangeOrthogonal
    (K : H₁ →L[𝕜] H₂) (g : H₂) (f : H₁) :
    K.IsLeastSquaresSolution g f ↔ g - K f ∈ K.rangeᗮ := by
  constructor
  · exact K.residual_mem_range_orthogonal g
  · intro horth
    rw [K.isLeastSquaresSolution_iff]
    intro h
    -- Recover the best-approximation value from the orthogonality hypothesis.
    have hresidual_eq : ‖g - K f‖ = ⨅ s : K.range, ‖g - s‖ := by
      exact
        ((K.range.norm_eq_iInf_iff_inner_eq_zero (show K f ∈ K.range from ⟨f, rfl⟩)).2
          ((Submodule.mem_orthogonal' _ _).1 horth))
    have hbdd : BddBelow (Set.range fun s : K.range ↦ ‖g - s‖) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact norm_nonneg _
    calc
      ‖K f - g‖ = ‖g - K f‖ := by rw [norm_sub_rev]
      _ = ⨅ s : K.range, ‖g - s‖ := hresidual_eq
      _ ≤ ‖g - K h‖ := ciInf_le hbdd ⟨K h, ⟨h, rfl⟩⟩
      _ = ‖K h - g‖ := by rw [norm_sub_rev]

/-- All least-squares solutions form the affine subspace `AffineSubspace.mk' f_ls K.ker` through a
chosen least-squares solution `f_ls`. -/
theorem isLeastSquaresSolution_iff_mem_affineSubspace
    (K : H₁ →L[𝕜] H₂) (g : H₂) {f_ls f : H₁}
    (hls : K.IsLeastSquaresSolution g f_ls) :
    K.IsLeastSquaresSolution g f ↔ f ∈ AffineSubspace.mk' f_ls K.ker := by
  constructor
  · intro hf
    -- Compare residuals of two least-squares solutions through orthogonality to the range.
    have horth_ls : g - K f_ls ∈ K.rangeᗮ := K.residual_mem_range_orthogonal g hls
    have horth_f : g - K f ∈ K.rangeᗮ := K.residual_mem_range_orthogonal g hf
    have hKsub_orth : K f - K f_ls ∈ K.rangeᗮ := by
      have hsub : (g - K f_ls) - (g - K f) ∈ K.rangeᗮ :=
        Submodule.sub_mem _ horth_ls horth_f
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub
    have hKsub_eq : K (f - f_ls) = K f - K f_ls := by
      simp [map_sub]
    have hKsub_range : K f - K f_ls ∈ K.range := by
      exact ⟨f - f_ls, hKsub_eq⟩
    rw [Submodule.mem_orthogonal'] at hKsub_orth
    have hzero : K f - K f_ls = 0 := by
      exact inner_self_eq_zero.mp (hKsub_orth _ hKsub_range)
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.sub_mem_ker_iff]
    exact sub_eq_zero.mp hzero
  · intro hf
    -- Any vector in the affine translate has the same image under `K`.
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.sub_mem_ker_iff] at hf
    rw [K.isLeastSquaresSolution_iff] at hls ⊢
    intro h
    have hres : ‖K f_ls - g‖ ≤ ‖K h - g‖ := hls h
    have hf' : K f_ls = K f := by
      simpa using hf.symm
    simpa [hf'] using hres

end

section

variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [complete₁ : CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [complete₂ : CompleteSpace H₂]

include complete₁ complete₂

-- The completeness assumptions are part of the statement and are unnecessary in the proof.
set_option linter.unusedSectionVars false in
/-- For a chosen least-squares solution `f_ls`, a vector `f` is a
least-squares minimum-norm solution of `K f = g` exactly when it is a least-squares solution and
its norm is minimal on `AffineSubspace.mk' f_ls K.ker`, expressed by `IsMinOn`. -/
theorem isLeastSquaresMinimumNormSolution_iff_isMinOn_norm_affineSubspace
    (K : H₁ →L[𝕜] H₂) (g : H₂) {f_ls f : H₁}
    (hls : K.IsLeastSquaresSolution g f_ls) :
    K.IsLeastSquaresMinimumNormSolution g f ↔
      K.IsLeastSquaresSolution g f ∧
        IsMinOn (fun h : H₁ ↦ ‖h‖) (AffineSubspace.mk' f_ls K.ker) f := by
  -- Rewrite the bundled minimum-norm predicate into its least-squares and pointwise norm parts.
  rw [K.isLeastSquaresMinimumNormSolution_iff]
  have hmemiff (h : H₁) :
      K.IsLeastSquaresSolution g h ↔ h ∈ AffineSubspace.mk' f_ls K.ker :=
    K.isLeastSquaresSolution_iff_mem_affineSubspace (g := g) (f_ls := f_ls) (f := h) hls
  constructor
  · rintro ⟨hf, hnorm⟩
    refine ⟨hf, ?_⟩
    -- Restrict the global norm comparison to the affine subspace of least-squares solutions.
    rw [isMinOn_iff]
    intro h hh
    exact hnorm h ((hmemiff h).mpr hh)
  · rintro ⟨hf, hmin⟩
    refine ⟨hf, ?_⟩
    -- Move each least-squares competitor into the affine subspace and apply minimality there.
    rw [isMinOn_iff] at hmin
    intro h hh
    exact hmin h ((hmemiff h).mp hh)

/-- Given a least-squares solution `f_ls`, a least-squares solution has minimum norm exactly
when its norm is at most the norm of every point of `AffineSubspace.mk' f_ls K.ker`. -/
theorem isLeastSquaresMinimumNormSolution_iff_norm_le_on_affineSubspace
    (K : H₁ →L[𝕜] H₂) (g : H₂) {f_ls f : H₁}
    (hls : K.IsLeastSquaresSolution g f_ls) :
    K.IsLeastSquaresMinimumNormSolution g f ↔
      K.IsLeastSquaresSolution g f ∧
        ∀ h ∈ AffineSubspace.mk' f_ls K.ker, ‖f‖ ≤ ‖h‖ := by
  simpa [isMinOn_iff] using
    K.isLeastSquaresMinimumNormSolution_iff_isMinOn_norm_affineSubspace g hls

end

section

variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- If the domain of `K` is complete, a least-squares minimum-norm solution lies
in the kernel complement `K.kerᗮ`. -/
theorem leastSquaresMinimumNormSolution_mem_kerOrthogonal
    (K : H₁ →L[𝕜] H₂) {g : H₂} {f : H₁}
    (hmin : K.IsLeastSquaresMinimumNormSolution g f) :
    f ∈ K.kerᗮ := by
  rw [K.isLeastSquaresMinimumNormSolution_iff] at hmin
  rcases hmin with ⟨hls, hnorm⟩
  -- Project `f` to `K.kerᗮ`; the kernel component is annihilated by `K`.
  have hmap_projection : K (K.kerᗮ.starProjection f) = K f := by
    calc
      K (K.kerᗮ.starProjection f) = K (f - K.ker.starProjection f) := by
        simp [Submodule.starProjection_orthogonal_val]
      _ = K f - K (K.ker.starProjection f) := by rw [map_sub]
      _ = K f := by
        have hker_projection : K (K.ker.starProjection f) = 0 := by
          exact
            LinearMap.mem_ker.mp
              (show K.ker.starProjection f ∈ K.ker from
                Submodule.coe_mem (K.ker.orthogonalProjectionOnto f))
        simp [hker_projection]
  have hls_projection : K.IsLeastSquaresSolution g (K.kerᗮ.starProjection f) := by
    -- The projected vector has the same residual, so it is still least-squares.
    rw [K.isLeastSquaresSolution_iff] at hls ⊢
    intro h
    rw [hmap_projection]
    exact hls h
  have hnorm_projection : ‖f‖ ≤ ‖K.kerᗮ.starProjection f‖ := hnorm _ hls_projection
  have hprojection_norm_le : ‖K.kerᗮ.starProjection f‖ ≤ ‖f‖ :=
    K.kerᗮ.norm_starProjection_apply_le f
  exact
    (Submodule.mem_iff_norm_starProjection K.kerᗮ f).2
      (le_antisymm hprojection_norm_le hnorm_projection)

end

section

open scoped InnerProduct

variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- For a continuous linear map between complete inner product spaces, a least-squares
solution is equivalently characterized by the normal equation
`T† (T f) = T† d`. -/
theorem isLeastSquaresSolution_iff_normalEquation
    (T : H₁ →L[𝕜] H₂) (d : H₂) (f : H₁) :
    T.IsLeastSquaresSolution d f ↔ ((T†) (T f) = (T†) d) := by
  constructor
  · intro hls
    have horth : d - T f ∈ T.rangeᗮ := T.residual_mem_range_orthogonal d hls
    rw [T.orthogonal_range, LinearMap.mem_ker] at horth
    have hsub : (T†) d - (T†) (T f) = 0 := by
      simpa [map_sub] using horth
    exact (sub_eq_zero.mp hsub).symm
  · intro hnormal
    have hf_range : T f ∈ T.range := ⟨f, rfl⟩
    -- Convert the normal equation back to orthogonality of the residual to `T.range`.
    have horth : d - T f ∈ T.rangeᗮ := by
      have hsub : (T†) d - (T†) (T f) = 0 := sub_eq_zero.mpr hnormal.symm
      have hker : (T†) (d - T f) = 0 := by
        simpa [map_sub] using hsub
      rw [T.orthogonal_range, LinearMap.mem_ker]
      exact hker
    have hbest : ‖d - T f‖ = ⨅ s : T.range, ‖d - s‖ := by
      refine (T.range.norm_eq_iInf_iff_inner_eq_zero hf_range).2 ?_
      rw [Submodule.mem_orthogonal'] at horth
      exact horth
    rw [T.isLeastSquaresSolution_iff]
    intro h
    have hbdd : BddBelow (Set.range fun s : T.range ↦ ‖d - s‖) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact norm_nonneg _
    calc
      ‖T f - d‖ = ‖d - T f‖ := norm_sub_rev _ _
      _ = ⨅ s : T.range, ‖d - s‖ := hbest
      _ ≤ ‖d - T h‖ := ciInf_le hbdd ⟨T h, ⟨h, rfl⟩⟩
      _ = ‖T h - d‖ := norm_sub_rev _ _

/-- For a continuous linear map between complete inner product spaces, minimizing the
unregularized least-squares cost functional
`f ↦ ‖T f - d‖ ^ 2` is equivalent to solving the normal equation
`T† (T f) = T† d`. -/
theorem isMinOn_residualNormSq_iff_normalEquation
    (T : H₁ →L[𝕜] H₂) (d : H₂) (f : H₁) :
    IsMinOn (fun h : H₁ ↦ ‖T h - d‖ ^ 2) Set.univ f ↔
      ((T†) (T f) = (T†) d) := by
  exact (T.isMinOn_residualNormSq_iff_isLeastSquaresSolution d f).trans
    (T.isLeastSquaresSolution_iff_normalEquation d f)

end

section

variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- The orthogonal projection of the complete codomain onto the closed range of `T`,
as a continuous linear endomorphism. -/
noncomputable abbrev closedRangeProjection (T : H₁ →L[𝕜] H₂)
    (hclosed : IsClosed (T.range : Set H₂)) : H₂ →L[𝕜] H₂ :=
  @Submodule.starProjection 𝕜 H₂ _ _ _ T.range
    (@Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 H₂ _ _ _ T.range
      hclosed.completeSpace_coe)

/-- The orthogonal projection onto the closed range of `T` takes values in `T.range`. -/
theorem closedRangeProjection_mem_range (T : H₁ →L[𝕜] H₂)
    (hclosed : IsClosed (T.range : Set H₂)) (y : H₂) :
    T.closedRangeProjection hclosed y ∈ T.range :=
  @Submodule.starProjection_apply_mem 𝕜 H₂ _ _ _ T.range
    (@Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 H₂ _ _ _ T.range
      hclosed.completeSpace_coe) y

/-- The orthogonal projection onto the closed range fixes every point in the range. -/
theorem closedRangeProjection_eq_self_of_mem_range (T : H₁ →L[𝕜] H₂)
    (hclosed : IsClosed (T.range : Set H₂)) {y : H₂} (hy : y ∈ T.range) :
    T.closedRangeProjection hclosed y = y :=
  (@Submodule.starProjection_eq_self_iff 𝕜 H₂ _ _ _ T.range
    (@Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 H₂ _ _ _ T.range
      hclosed.completeSpace_coe) y).2 hy

/-- The orthogonal projection onto the closed range vanishes on its orthogonal complement. -/
theorem closedRangeProjection_eq_zero_of_mem_orthogonalRange (T : H₁ →L[𝕜] H₂)
    (hclosed : IsClosed (T.range : Set H₂)) {y : H₂} (hy : y ∈ T.rangeᗮ) :
    T.closedRangeProjection hclosed y = 0 :=
  (@Submodule.starProjection_apply_eq_zero_iff 𝕜 H₂ _ _ _ T.range
    (@Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 H₂ _ _ _ T.range
      hclosed.completeSpace_coe) y).2 hy

/-- For a continuous linear map with closed range in a complete inner product space, a candidate
minimizes the residual norm exactly when its image is the orthogonal projection of the datum
onto the range. -/
theorem isLeastSquaresSolution_iff_eq_closedRangeProjection (T : H₁ →L[𝕜] H₂)
    (hclosed : IsClosed (T.range : Set H₂)) (y : H₂) (x : H₁) :
    T.IsLeastSquaresSolution y x ↔ T x = T.closedRangeProjection hclosed y := by
  have hproj := @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 H₂ _ _ _ T.range
    hclosed.completeSpace_coe
  rw [T.isLeastSquaresSolution_iff_residual_mem_rangeOrthogonal]
  constructor
  · intro horth
    exact (@Submodule.eq_starProjection_of_mem_orthogonal 𝕜 H₂ _ _ _ T.range hproj
      y (T x) ⟨x, rfl⟩ horth).symm
  · intro hx
    rw [hx]
    exact @Submodule.sub_starProjection_mem_orthogonal 𝕜 H₂ _ _ _ T.range hproj y

variable [CompleteSpace H₁]

/-- For a continuous linear map with closed range between complete inner product spaces, the
image of a candidate equals the orthogonal projection of the datum onto the range exactly when
the candidate satisfies the normal equation. -/
theorem eq_closedRangeProjection_iff_normal_equation (T : H₁ →L[𝕜] H₂)
    (hclosed : IsClosed (T.range : Set H₂)) (y : H₂) (x : H₁) :
    T x = T.closedRangeProjection hclosed y ↔ adjoint T (T x) = adjoint T y :=
  (T.isLeastSquaresSolution_iff_eq_closedRangeProjection hclosed y x).symm.trans
    (T.isLeastSquaresSolution_iff_normalEquation y x)

/-- For a continuous linear map with closed range between complete inner product spaces, every
datum admits a least-squares solution. For each candidate, minimizing the residual norm,
mapping to the orthogonal projection of the datum onto the range, and satisfying the normal
equation are equivalent. -/
theorem leastSquares_tfae_and_exists_of_closed_range (T : H₁ →L[𝕜] H₂)
    (hclosed : IsClosed (T.range : Set H₂)) (y : H₂) :
    (∃ x : H₁, T.IsLeastSquaresSolution y x) ∧
      ∀ x : H₁, List.TFAE
        [T.IsLeastSquaresSolution y x,
          T x = T.closedRangeProjection hclosed y,
          adjoint T (T x) = adjoint T y] := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := T.closedRangeProjection_mem_range hclosed y
    exact ⟨x, (T.isLeastSquaresSolution_iff_eq_closedRangeProjection hclosed y x).2 hx⟩
  · intro x
    apply List.tfae_of_forall (b := T.IsLeastSquaresSolution y x)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Iff.rfl
    · exact (T.isLeastSquaresSolution_iff_eq_closedRangeProjection hclosed y x).symm
    · exact (T.eq_closedRangeProjection_iff_normal_equation hclosed y x).symm.trans
        (T.isLeastSquaresSolution_iff_eq_closedRangeProjection hclosed y x).symm

end

section

variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- In a complete real inner product space, the orthogonal projection onto the closed range
of a continuous linear map agrees with the metric projection onto that range. -/
theorem closedRangeProjection_eq_projectionPoint (T : H₁ →L[ℝ] H₂)
    (hclosed : IsClosed (T.range : Set H₂)) (y : H₂) :
    T.closedRangeProjection hclosed y =
      projectionPoint (T.range : Set H₂)
        (isChebyshev_of_nonempty_isClosed_convex ⟨0, T.range.zero_mem⟩
          hclosed T.range.convex) y := by
  have hp_mem := T.closedRangeProjection_mem_range hclosed y
  have horth : y - T.closedRangeProjection hclosed y ∈ T.rangeᗮ :=
    @Submodule.sub_starProjection_mem_orthogonal ℝ H₂ _ _ _ T.range
      (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ H₂ _ _ _ T.range
        hclosed.completeSpace_coe) y
  refine (eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos
    (isChebyshev_of_nonempty_isClosed_convex ⟨0, T.range.zero_mem⟩
      hclosed T.range.convex) T.range.convex).2 ⟨hp_mem, ?_⟩
  intro r hr
  have hr_sub : r - T.closedRangeProjection hclosed y ∈ T.range :=
    T.range.sub_mem hr hp_mem
  have hzero := (Submodule.mem_orthogonal' T.range _).1 horth _ hr_sub
  simpa only [real_inner_comm] using le_of_eq hzero

end

end ContinuousLinearMap
