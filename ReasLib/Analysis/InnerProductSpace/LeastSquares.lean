module

public import ReasLib.Analysis.Normed.LeastSquares
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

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

end ContinuousLinearMap
