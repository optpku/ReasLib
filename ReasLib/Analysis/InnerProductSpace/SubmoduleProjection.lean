/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ReasLib.Analysis.Normed.Projection

/-!
# Best approximation from an inner product subspace

A best approximation from a submodule is unique and its residual is orthogonal
to the submodule. An orthogonal projection gives the best approximation when one
is available, including for complete or finite-dimensional subspaces. In a
finite basis the coefficients solve a Gram matrix system. In an orthonormal
basis they are the inner products with the basis vectors.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 2.
-/

public section

universe u v

namespace Submodule

variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Any two best approximations to `f` from a submodule `S` coincide. -/
theorem eq_of_mem_projection_mapping {S : Submodule 𝕜 E} {f s₁ s₂ : E}
    (hs₁ : s₁ ∈ P[(S : Set E)] f) (hs₂ : s₂ ∈ P[(S : Set E)] f) : s₁ = s₂ := by
  rcases mem_projection_mapping_iff_mem_norm_eq_iInf.mp hs₁ with ⟨hs₁_mem, hs₁_eq⟩
  rcases mem_projection_mapping_iff_mem_norm_eq_iInf.mp hs₂ with ⟨hs₂_mem, hs₂_eq⟩
  have horth₁ : f - s₁ ∈ Sᗮ :=
    (S.mem_orthogonal' _).mpr ((S.norm_eq_iInf_iff_inner_eq_zero hs₁_mem).mp hs₁_eq)
  have horth₂ : f - s₂ ∈ Sᗮ :=
    (S.mem_orthogonal' _).mpr ((S.norm_eq_iInf_iff_inner_eq_zero hs₂_mem).mp hs₂_eq)
  have hsub_mem : s₁ - s₂ ∈ S := S.sub_mem hs₁_mem hs₂_mem
  have hsub_orth : s₁ - s₂ ∈ Sᗮ := by
    simpa only [sub_sub_sub_cancel_left] using (Sᗮ).sub_mem horth₂ horth₁
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((S.mem_orthogonal' _).mp hsub_orth _ hsub_mem))

/-- If `sStar` is a best approximation to `f` from `S`, the residual `sStar - f` belongs to
the orthogonal complement of `S`. -/
theorem sub_mem_orthogonal_of_mem_projection_mapping (S : Submodule 𝕜 E) {f sStar : E}
    (hsStar : sStar ∈ P[(S : Set E)] f) : sStar - f ∈ Sᗮ := by
  obtain ⟨hsStar_mem, hsStar_eq⟩ := mem_projection_mapping_iff_mem_norm_eq_iInf.mp hsStar
  have horth : f - sStar ∈ Sᗮ :=
    (S.mem_orthogonal' _).mpr ((S.norm_eq_iInf_iff_inner_eq_zero hsStar_mem).mp hsStar_eq)
  simpa only [neg_sub] using (Sᗮ).neg_mem horth

/-- If `sStar` is a best approximation to `f` from `S`, the inner product of `sStar - f`
with any vector `s ∈ S` is zero. -/
theorem inner_eq_zero_of_mem_projection_mapping (S : Submodule 𝕜 E) {f sStar s : E}
    (hsStar : sStar ∈ P[(S : Set E)] f) (hs : s ∈ S) : inner 𝕜 (sStar - f) s = 0 :=
  (S.mem_orthogonal' _).mp (S.sub_mem_orthogonal_of_mem_projection_mapping hsStar) s hs

/-- If `S` admits an orthogonal projection, then `S.starProjection f` is a best approximation
to `f` from `S`. -/
theorem starProjection_mem_projection_mapping (S : Submodule 𝕜 E) [S.HasOrthogonalProjection]
    (f : E) : S.starProjection f ∈ P[(S : Set E)] f :=
  mem_projection_mapping_iff_mem_norm_eq_iInf.mpr
    ⟨S.starProjection_apply_mem f, starProjection_minimal (U := S) f⟩

/-- If `S` admits an orthogonal projection, its orthogonal projection of `f` equals any best
approximation to `f` from `S`. -/
theorem eq_starProjection_of_mem_projection_mapping (S : Submodule 𝕜 E)
    [S.HasOrthogonalProjection] {f sStar : E} (hsStar : sStar ∈ P[(S : Set E)] f) :
    S.starProjection f = sStar :=
  eq_of_mem_projection_mapping (S.starProjection_mem_projection_mapping f) hsStar

/-- Every vector has a best approximation from a complete subspace. -/
theorem exists_mem_projection_mapping_of_isComplete {S : Submodule 𝕜 E}
    (hS : IsComplete (S : Set E)) (f : E) : ∃ sStar, sStar ∈ P[(S : Set E)] f := by
  obtain ⟨sStar, hsStar_mem, hsStar_eq⟩ := S.exists_norm_eq_iInf_of_complete_subspace hS f
  exact ⟨sStar, mem_projection_mapping_iff_mem_norm_eq_iInf.mpr ⟨hsStar_mem, hsStar_eq⟩⟩

/-- Every vector in a complete inner product space has a best approximation from a closed
subspace. -/
theorem exists_mem_projection_mapping_of_isClosed {S : Submodule 𝕜 E} [CompleteSpace E]
    (hS : IsClosed (S : Set E)) (f : E) : ∃ sStar, sStar ∈ P[(S : Set E)] f :=
  exists_mem_projection_mapping_of_isComplete hS.isComplete f

/-- Every vector has a best approximation from a finite-dimensional subspace. -/
theorem exists_mem_projection_mapping_of_finiteDimensional {S : Submodule 𝕜 E}
    [FiniteDimensional 𝕜 S] (f : E) : ∃ sStar, sStar ∈ P[(S : Set E)] f :=
  exists_mem_projection_mapping_of_isComplete S.complete_of_finiteDimensional f

open scoped BigOperators InnerProductSpace
open Module

universe w

/-- If `s - f ∈ Sᗮ`, then every `u : S` has the same inner
product with `s` as with `f`. -/
lemma inner_eq_inner_of_sub_mem_orthogonal
    {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (S : Submodule 𝕜 E) {f s : E} (horth : s - f ∈ Sᗮ) (u : S) :
    ⟪(u : E), s⟫_𝕜 = ⟪(u : E), f⟫_𝕜 := by
  -- Rewrite the orthogonality condition into the coefficient identity needed below.
  have hzero : ⟪(u : E), s - f⟫_𝕜 = 0 := S.inner_right_of_mem_orthogonal u.property horth
  simpa [inner_sub_right, sub_eq_zero] using hzero

/-- If `s ∈ S` and the residual `s - f` lies in `Sᗮ`, then the coordinates of `s` in a finite basis `φ`
satisfy the Gram-matrix normal equations. -/
theorem gram_mulVec_repr_of_sub_mem_orthogonal
    {𝕜 : Type u} {E : Type v} {ι : Type w} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (S : Submodule 𝕜 E) (φ : Basis ι 𝕜 S)
    {f s : E} (hs : s ∈ S) (horth : s - f ∈ Sᗮ) :
    Matrix.mulVec (Matrix.gram 𝕜 (fun i ↦ (φ i : E))) (fun i ↦ φ.repr ⟨s, hs⟩ i) =
      fun i ↦ ⟪(φ i : E), f⟫_𝕜 := by
  ext i
  -- Expand `s` in the basis `φ`, but work in the ambient space `E`.
  have hinner :
      ⟪(φ i : E), ↑(∑ j, φ.repr ⟨s, hs⟩ j • φ j : S)⟫_𝕜 = ⟪(φ i : E), s⟫_𝕜 := by
    exact congrArg (fun x : S => ⟪(φ i : E), (x : E)⟫_𝕜) (φ.sum_repr ⟨s, hs⟩)
  -- Orthogonality of `s - f` replaces the coefficient target `⟪φ i, s⟫` by `⟪φ i, f⟫`.
  -- The left side is the `i`th entry of the Gram-matrix system, so the proof is a short `calc`.
  calc
    (Matrix.mulVec (Matrix.gram 𝕜 (fun j ↦ (φ j : E))) (fun j ↦ φ.repr ⟨s, hs⟩ j)) i =
        ⟪(φ i : E), ↑(∑ j, φ.repr ⟨s, hs⟩ j • φ j : S)⟫_𝕜 := by
      calc
        (Matrix.mulVec (Matrix.gram 𝕜 (fun j ↦ (φ j : E))) (fun j ↦ φ.repr ⟨s, hs⟩ j)) i =
            ∑ j, ⟪(φ i : E), (φ j : E)⟫_𝕜 * φ.repr ⟨s, hs⟩ j := by
          simp [Matrix.mulVec, dotProduct, Matrix.gram_apply]
        _ = ∑ j, φ.repr ⟨s, hs⟩ j * ⟪(φ i : E), (φ j : E)⟫_𝕜 := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [mul_comm]
        _ = ⟪(φ i : E), ↑(∑ j, φ.repr ⟨s, hs⟩ j • φ j : S)⟫_𝕜 := by
          rw [Submodule.coe_sum]
          simp only [Submodule.coe_smul_of_tower]
          symm
          simp only [inner_sum, inner_smul_right]
    _ = ⟪(φ i : E), s⟫_𝕜 := hinner
    _ = ⟪(φ i : E), f⟫_𝕜 := inner_eq_inner_of_sub_mem_orthogonal S horth (φ i)

/-- For a finite basis `φ` of a subspace `S`, the coordinate vector of a best
approximation `sStar ∈ P[(S : Set E)] f` solves the Gram-matrix normal equations. -/
theorem gram_mulVec_repr_of_mem_projection_mapping
    {𝕜 : Type u} {E : Type v} {ι : Type w} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (S : Submodule 𝕜 E) (φ : Basis ι 𝕜 S)
    {f sStar : E} (hsStar : sStar ∈ P[(S : Set E)] f) :
    Matrix.mulVec (Matrix.gram 𝕜 (fun i ↦ (φ i : E)))
      (fun i ↦ φ.repr ⟨sStar, mem_of_mem_projection_mapping hsStar⟩ i) =
      fun i ↦ ⟪(φ i : E), f⟫_𝕜 :=
  gram_mulVec_repr_of_sub_mem_orthogonal S φ (mem_of_mem_projection_mapping hsStar)
    (Submodule.sub_mem_orthogonal_of_mem_projection_mapping S hsStar)

/-- If `s ∈ S` and the residual `s - f` lies in `Sᗮ`, then a finite orthonormal basis `φ` of `S`
expands `s` using the coefficients `⟪φ i, f⟫_𝕜`. -/
theorem eq_sum_inner_orthonormalBasis_of_sub_mem_orthogonal
    {𝕜 : Type u} {E : Type v} {ι : Type w} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (S : Submodule 𝕜 E)
    (φ : OrthonormalBasis ι 𝕜 S) {f s : E} (hs : s ∈ S) (horth : s - f ∈ Sᗮ) :
    s = ∑ i, ⟪(φ i : E), f⟫_𝕜 • (φ i : E) := by
  -- Expand `s` in the orthonormal basis of `S` and transport the identity to `E`.
  have hsum : ((↑(∑ i, ⟪φ i, ⟨s, hs⟩⟫_𝕜 • φ i : S) : E) = s) := by
    exact congrArg (fun x : S => (x : E)) (φ.sum_repr' ⟨s, hs⟩)
  -- Replace each coefficient using orthogonality of the residual.
  calc
    s = (↑(∑ i, ⟪φ i, ⟨s, hs⟩⟫_𝕜 • φ i : S) : E) := hsum.symm
    _ = ∑ i, ⟪(φ i : E), s⟫_𝕜 • (φ i : E) := by simp
    _ = ∑ i, ⟪(φ i : E), f⟫_𝕜 • (φ i : E) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [inner_eq_inner_of_sub_mem_orthogonal S horth (φ i)]

/-- For a finite orthonormal basis `φ` of a subspace `S`, a best approximation
`sStar ∈ P[(S : Set E)] f` is the sum of the basis vectors weighted by the inner
products `⟪φ i, f⟫_𝕜`. -/
theorem eq_sum_inner_orthonormalBasis_of_mem_projection_mapping
    {𝕜 : Type u} {E : Type v} {ι : Type w} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (S : Submodule 𝕜 E)
    (φ : OrthonormalBasis ι 𝕜 S) {f sStar : E} (hsStar : sStar ∈ P[(S : Set E)] f) :
    sStar = ∑ i, ⟪(φ i : E), f⟫_𝕜 • (φ i : E) :=
  eq_sum_inner_orthonormalBasis_of_sub_mem_orthogonal S φ (mem_of_mem_projection_mapping hsStar)
    (Submodule.sub_mem_orthogonal_of_mem_projection_mapping S hsStar)

end Submodule
