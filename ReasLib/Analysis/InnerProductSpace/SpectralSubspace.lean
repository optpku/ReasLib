/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Spectral subspaces of symmetric endomorphisms

An eigenvalue set selects a subspace spanned by the corresponding orthonormal eigenbasis
vectors. Its orthogonal projection commutes with the operator, and distances of selected
eigenvalues from a scalar shift give norm bounds on the subspace.
-/

public section

open Module
open scoped InnerProductSpace

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable {A : E →ₗ[𝕜] E}

/--
The spectral subspace spanned by the sorted eigenvectors whose eigenvalues lie in `I`.
All eigenbasis vectors at a selected eigenvalue are included.
-/
@[expose] noncomputable def spectralSubspace {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) : Submodule 𝕜 E :=
  Submodule.span 𝕜
    (Set.range fun i : { i : Fin n // hA.eigenvalues hn i ∈ I } =>
      hA.eigenvectorBasis hn i)

/--
The orthogonal projection onto the span of the eigenbasis vectors with eigenvalues in `I`,
viewed as a linear map.
-/
@[expose] noncomputable def spectralProjection {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) : E →ₗ[𝕜] E :=
  ((hA.spectralSubspace hn I).starProjection : E →L[𝕜] E)

/-- The eigenbasis vectors selected by `I` belong to the corresponding spectral subspace. -/
theorem eigenvectorBasis_mem_spectralSubspace {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) {I : Set ℝ} {i : Fin n}
    (hi : hA.eigenvalues hn i ∈ I) :
    hA.eigenvectorBasis hn i ∈ hA.spectralSubspace hn I :=
  Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- A spectral subspace is invariant under the corresponding self-adjoint operator. -/
theorem map_mem_spectralSubspace {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) {x : E}
    (hx : x ∈ hA.spectralSubspace hn I) :
    A x ∈ hA.spectralSubspace hn I := by
  let S : Submodule 𝕜 E := hA.spectralSubspace hn I
  refine Submodule.span_induction
    (p := fun y _ => A y ∈ S)
    (s := Set.range fun i : { i : Fin n // hA.eigenvalues hn i ∈ I } =>
      hA.eigenvectorBasis hn i)
    ?_ ?_ ?_ ?_ (by simpa [spectralSubspace, S] using hx)
  · rintro y ⟨i, rfl⟩
    rw [hA.apply_eigenvectorBasis hn i]
    exact S.smul_mem _ (hA.eigenvectorBasis_mem_spectralSubspace hn i.property)
  · simp [S]
  · intro y z _ _ hy hz
    simpa [map_add] using S.add_mem hy hz
  · intro c y _ hy
    simpa [map_smul] using S.smul_mem c hy

/-- The orthogonal complement of a spectral subspace is also invariant. -/
theorem map_mem_spectralSubspace_orthogonal {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) {x : E}
    (hx : x ∈ (hA.spectralSubspace hn I)ᗮ) :
    A x ∈ (hA.spectralSubspace hn I)ᗮ := by
  intro y hy
  rw [← hA y x]
  exact ((hA.spectralSubspace hn I).mem_orthogonal x).mp hx
    (A y) (hA.map_mem_spectralSubspace hn I hy)

/-- A self-adjoint operator commutes with each of its spectral projections. -/
theorem comp_spectralProjection_eq_spectralProjection_comp {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) (I : Set ℝ) :
    A.comp (hA.spectralProjection hn I) =
      (hA.spectralProjection hn I).comp A := by
  ext x
  let S : Submodule 𝕜 E := hA.spectralSubspace hn I
  have hmem : A (hA.spectralProjection hn I x) ∈ S := by
    exact hA.map_mem_spectralSubspace hn I
      (by
        unfold spectralProjection
        exact Submodule.starProjection_apply_mem S x)
  have hxorth : x - hA.spectralProjection hn I x ∈ Sᗮ := by
    unfold spectralProjection
    exact Submodule.sub_starProjection_mem_orthogonal x
  have hortho : A x - A (hA.spectralProjection hn I x) ∈ Sᗮ := by
    simpa [map_sub, S] using hA.map_mem_spectralSubspace_orthogonal hn I hxorth
  change A (hA.spectralProjection hn I x) = hA.spectralProjection hn I (A x)
  symm
  unfold spectralProjection
  exact Submodule.eq_starProjection_of_mem_orthogonal hmem hortho

/-- A centered self-adjoint operator commutes with its spectral projections. -/
theorem shifted_comp_spectralProjection_eq_spectralProjection_comp_shifted {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) (I : Set ℝ) (c : ℝ) :
    (A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)).comp (hA.spectralProjection hn I) =
      (hA.spectralProjection hn I).comp
        (A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) := by
  ext x
  have hcomm := LinearMap.congr_fun
    (hA.comp_spectralProjection_eq_spectralProjection_comp hn I) x
  change
    A (hA.spectralProjection hn I x) - (c : 𝕜) • hA.spectralProjection hn I x =
      hA.spectralProjection hn I (A x - (c : 𝕜) • x)
  change A (hA.spectralProjection hn I x) = hA.spectralProjection hn I (A x) at hcomm
  rw [hcomm]
  simp [map_sub, map_smul]

/--
Coordinates outside the selected eigenvalue set vanish for vectors in a spectral subspace.
-/
theorem eigenvectorBasis_repr_eq_zero_of_mem_spectralSubspace {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) {I : Set ℝ}
    {j : Fin n} (hj : hA.eigenvalues hn j ∉ I) {x : E}
    (hx : x ∈ hA.spectralSubspace hn I) :
    (hA.eigenvectorBasis hn).repr x j = 0 := by
  rw [OrthonormalBasis.repr_apply_apply]
  let b := hA.eigenvectorBasis hn
  change inner 𝕜 (b j) x = 0
  exact Submodule.span_induction
    (p := fun y _ => inner 𝕜 (b j) y = 0)
    (s := Set.range fun i : { i : Fin n // hA.eigenvalues hn i ∈ I } =>
      hA.eigenvectorBasis hn i)
    (fun y hy => by
      rcases hy with ⟨i, rfl⟩
      have hne : j ≠ i := by
        intro hji
        exact hj (by simpa [hji] using i.property)
      simpa [b] using b.inner_eq_zero hne)
    (by simp)
    (fun y z _ _ hiy hiz => by simp [inner_add_right, hiy, hiz])
    (fun c y _ hiy => by rw [inner_smul_right, hiy, mul_zero])
    (by simpa [spectralSubspace] using hx)

/--
If all coordinates outside the selected eigenvalue set vanish, then the vector belongs to the
corresponding spectral subspace.
-/
theorem mem_spectralSubspace_of_eigenvectorBasis_repr_eq_zero {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) {I : Set ℝ} {x : E}
    (hzero : ∀ j : Fin n, hA.eigenvalues hn j ∉ I →
      (hA.eigenvectorBasis hn).repr x j = 0) :
    x ∈ hA.spectralSubspace hn I := by
  let b := hA.eigenvectorBasis hn
  have hsupp : ↑(b.toBasis.repr x).support ⊆
      {j : Fin n | hA.eigenvalues hn j ∈ I} := by
    intro j hj
    by_contra hnot
    have hzero' : b.toBasis.repr x j = 0 := by
      rw [b.coe_toBasis_repr_apply]
      exact hzero j hnot
    exact (Finsupp.mem_support_iff.mp hj) hzero'
  have hxspan : x ∈ Submodule.span 𝕜
      (b '' {j : Fin n | hA.eigenvalues hn j ∈ I}) :=
    (b.toBasis.mem_span_image (s := {j : Fin n | hA.eigenvalues hn j ∈ I})).2 hsupp
  unfold spectralSubspace
  refine (Submodule.span_mono ?_) hxspan
  rintro y ⟨j, hj, rfl⟩
  exact ⟨⟨j, hj⟩, rfl⟩

/-- If no eigenvalue is selected by `I`, then the corresponding spectral subspace is trivial. -/
theorem spectralSubspace_eq_bot_of_forall_eigenvalues_notMem {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) {I : Set ℝ}
    (hnot : ∀ i : Fin n, hA.eigenvalues hn i ∉ I) :
    hA.spectralSubspace hn I = ⊥ := by
  ext x
  constructor
  · intro hx
    have hrepr : (hA.eigenvectorBasis hn).repr x = 0 := by
      ext i
      exact hA.eigenvectorBasis_repr_eq_zero_of_mem_spectralSubspace hn (hnot i) hx
    have hx0 : x = 0 := (hA.eigenvectorBasis hn).repr.injective (by simpa using hrepr)
    rw [hx0]
    exact Submodule.zero_mem ⊥
  · intro hx
    rw [Submodule.mem_bot] at hx
    rw [hx]
    exact Submodule.zero_mem _

/--
If the selected set contains the eigenvalues at all indices except `k` and excludes the
eigenvalue at `k`, its spectral subspace is the orthogonal complement of the `k`th eigendirection.
-/
theorem spectralSubspace_eq_orthogonal_span_eigenvectorBasis {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) {I : Set ℝ} {k : Fin n}
    (hk_not : hA.eigenvalues hn k ∉ I)
    (hmem : ∀ j : Fin n, j ≠ k → hA.eigenvalues hn j ∈ I) :
    hA.spectralSubspace hn I = (𝕜 ∙ hA.eigenvectorBasis hn k)ᗮ := by
  ext x
  constructor
  · intro hx
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [← OrthonormalBasis.repr_apply_apply]
    exact hA.eigenvectorBasis_repr_eq_zero_of_mem_spectralSubspace hn hk_not hx
  · intro hx
    refine hA.mem_spectralSubspace_of_eigenvectorBasis_repr_eq_zero hn ?_
    intro j hj
    have hjk : j = k := by
      by_contra hne
      exact hj (hmem j hne)
    subst j
    rw [OrthonormalBasis.repr_apply_apply]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx)

/-- Coordinates of a centered self-adjoint operator in its eigenbasis. -/
theorem eigenvectorBasis_repr_shifted_apply {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (c : ℝ) (x : E) (i : Fin n) :
    (hA.eigenvectorBasis hn).repr
        ((A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) x) i =
      (((hA.eigenvalues hn i - c : ℝ) : 𝕜) *
        (hA.eigenvectorBasis hn).repr x i) := by
  simp [hA.eigenvectorBasis_apply_self_apply hn x i, sub_eq_add_neg, add_mul,
    Algebra.smul_def]

/--
Parseval identity in the self-adjoint eigenbasis, stated with the same coordinates used in the
Rayleigh-numerator expansion.
-/
theorem norm_sq_eq_sum_norm_sq_repr {T : E →ₗ[𝕜] E} {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (x : E) :
    ‖x‖ ^ 2 = ∑ i : Fin n, ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by
  let b := hT.eigenvectorBasis hn
  calc
    ‖x‖ ^ 2 = ‖b.repr x‖ ^ 2 := by
      rw [b.repr.norm_map]
    _ = ∑ i : Fin n, ‖b.repr x i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]

/--
If all selected eigenvalues lie in `[c - r, c + r]`, then the centered operator
`A - cI` has norm at most `r` on the corresponding spectral subspace.
-/
theorem norm_shifted_apply_le_of_mem_spectralSubspace {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) {I : Set ℝ} {c r : ℝ} (hr : 0 ≤ r)
    (hI : ∀ i : Fin n, hA.eigenvalues hn i ∈ I →
      |hA.eigenvalues hn i - c| ≤ r) {x : E}
    (hx : x ∈ hA.spectralSubspace hn I) :
    ‖(A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) x‖ ≤ r * ‖x‖ := by
  let b := hA.eigenvectorBasis hn
  let T : E →ₗ[𝕜] E := A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)
  have hterm : ∀ i : Fin n,
      ‖b.repr (T x) i‖ ^ 2 ≤ r ^ 2 * ‖b.repr x i‖ ^ 2 := by
    intro i
    by_cases hi : hA.eigenvalues hn i ∈ I
    · have hcoeff :
          ‖(((hA.eigenvalues hn i - c : ℝ) : 𝕜))‖ ≤ r := by
        rw [RCLike.norm_ofReal]
        exact hI i hi
      rw [show T x = (A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) x by rfl]
      rw [hA.eigenvectorBasis_repr_shifted_apply hn c x i]
      calc
        ‖(((hA.eigenvalues hn i - c : ℝ) : 𝕜) * b.repr x i)‖ ^ 2 =
            ‖(((hA.eigenvalues hn i - c : ℝ) : 𝕜))‖ ^ 2 * ‖b.repr x i‖ ^ 2 := by
          rw [norm_mul]
          ring
        _ ≤ r ^ 2 * ‖b.repr x i‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            ((sq_le_sq₀ (norm_nonneg _) hr).mpr hcoeff) (sq_nonneg _)
    · have hzero : b.repr x i = 0 :=
        hA.eigenvectorBasis_repr_eq_zero_of_mem_spectralSubspace hn hi hx
      rw [show T x = (A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) x by rfl]
      rw [hA.eigenvectorBasis_repr_shifted_apply hn c x i, hzero, mul_zero]
      simp
  have hsq :
      ‖T x‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
    calc
      ‖T x‖ ^ 2 = ∑ i : Fin n, ‖b.repr (T x) i‖ ^ 2 := by
        exact norm_sq_eq_sum_norm_sq_repr hA hn (T x)
      _ ≤ ∑ i : Fin n, r ^ 2 * ‖b.repr x i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = r ^ 2 * ∑ i : Fin n, ‖b.repr x i‖ ^ 2 := by
        rw [Finset.mul_sum]
      _ = r ^ 2 * ‖x‖ ^ 2 := by
        rw [← norm_sq_eq_sum_norm_sq_repr hA hn x]
      _ = (r * ‖x‖) ^ 2 := by
        ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg x))).mp hsq

/--
If all selected eigenvalues are at distance at least `r` from `c`, then the centered operator
`A - cI` expands the corresponding spectral subspace by at least `r`.
-/
theorem mul_norm_le_norm_shifted_apply_of_mem_spectralSubspace {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) {J : Set ℝ} {c r : ℝ}
    (hr : 0 ≤ r) (hJ : ∀ i : Fin n, hA.eigenvalues hn i ∈ J →
      r ≤ |hA.eigenvalues hn i - c|) {x : E}
    (hx : x ∈ hA.spectralSubspace hn J) :
    r * ‖x‖ ≤ ‖(A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) x‖ := by
  let b := hA.eigenvectorBasis hn
  let T : E →ₗ[𝕜] E := A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)
  have hterm : ∀ i : Fin n,
      r ^ 2 * ‖b.repr x i‖ ^ 2 ≤ ‖b.repr (T x) i‖ ^ 2 := by
    intro i
    by_cases hi : hA.eigenvalues hn i ∈ J
    · have hcoeff :
          r ≤ ‖(((hA.eigenvalues hn i - c : ℝ) : 𝕜))‖ := by
        rw [RCLike.norm_ofReal]
        exact hJ i hi
      rw [show T x = (A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) x by rfl]
      rw [hA.eigenvectorBasis_repr_shifted_apply hn c x i]
      calc
        r ^ 2 * ‖b.repr x i‖ ^ 2 ≤
            ‖(((hA.eigenvalues hn i - c : ℝ) : 𝕜))‖ ^ 2 * ‖b.repr x i‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            ((sq_le_sq₀ hr (norm_nonneg _)).mpr hcoeff) (sq_nonneg _)
        _ = ‖(((hA.eigenvalues hn i - c : ℝ) : 𝕜) * b.repr x i)‖ ^ 2 := by
          rw [norm_mul]
          ring
    · have hzero : b.repr x i = 0 :=
        hA.eigenvectorBasis_repr_eq_zero_of_mem_spectralSubspace hn hi hx
      simp [hzero]
  have hsq :
      (r * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 := by
    calc
      (r * ‖x‖) ^ 2 = r ^ 2 * ‖x‖ ^ 2 := by
        ring
      _ = r ^ 2 * ∑ i : Fin n, ‖b.repr x i‖ ^ 2 := by
        rw [norm_sq_eq_sum_norm_sq_repr hA hn x]
      _ = ∑ i : Fin n, r ^ 2 * ‖b.repr x i‖ ^ 2 := by
        rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin n, ‖b.repr (T x) i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = ‖T x‖ ^ 2 := by
        rw [norm_sq_eq_sum_norm_sq_repr hA hn (T x)]
  exact (sq_le_sq₀ (mul_nonneg hr (norm_nonneg x)) (norm_nonneg _)).mp hsq

/--
If the range of `S` lies in a spectral subspace on which `A - cI` expands by at least `r`,
then `r * ‖S‖ ≤ ‖(A - cI)S‖`.
-/
theorem mul_norm_le_norm_shifted_comp_of_forall_mem_spectralSubspace {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) {J : Set ℝ} {c r : ℝ}
    (hr : 0 ≤ r) (hJ : ∀ i : Fin n, hA.eigenvalues hn i ∈ J →
      r ≤ |hA.eigenvalues hn i - c|)
    (S : E →L[𝕜] E) (hS : ∀ x : E, S x ∈ hA.spectralSubspace hn J) :
    r * ‖S‖ ≤
      ‖(A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)).toContinuousLinearMap.comp S‖ := by
  by_cases hr0 : r = 0
  · simp [hr0]
  have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  let T : E →ₗ[𝕜] E := A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)
  have hbound :
      ‖S‖ ≤ r⁻¹ * ‖T.toContinuousLinearMap.comp S‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (inv_nonneg.mpr hr) (norm_nonneg _)) ?_
    intro x
    have hexpand : r * ‖S x‖ ≤ ‖T (S x)‖ := by
      exact hA.mul_norm_le_norm_shifted_apply_of_mem_spectralSubspace hn hr hJ (hS x)
    have hop : ‖T (S x)‖ ≤ ‖T.toContinuousLinearMap.comp S‖ * ‖x‖ := by
      simpa [T] using (T.toContinuousLinearMap.comp S).le_opNorm x
    calc
      ‖S x‖ = r⁻¹ * (r * ‖S x‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hrpos.ne', one_mul]
      _ ≤ r⁻¹ * ‖T (S x)‖ :=
        mul_le_mul_of_nonneg_left hexpand (inv_nonneg.mpr hr)
      _ ≤ r⁻¹ * (‖T.toContinuousLinearMap.comp S‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left hop (inv_nonneg.mpr hr)
      _ = (r⁻¹ * ‖T.toContinuousLinearMap.comp S‖) * ‖x‖ := by
        ring
  calc
    r * ‖S‖ ≤ r * (r⁻¹ * ‖T.toContinuousLinearMap.comp S‖) :=
      mul_le_mul_of_nonneg_left hbound hr
    _ = ‖T.toContinuousLinearMap.comp S‖ := by
      rw [← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul]

/--
If the eigenvalues selected by the spectral projection `P` lie in `[c - r, c + r]`,
then `‖(A - cI)P‖ ≤ r`.
-/
theorem norm_shifted_comp_spectralProjection_le {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) {I : Set ℝ} {c r : ℝ} (hr : 0 ≤ r)
    (hI : ∀ i : Fin n, hA.eigenvalues hn i ∈ I →
      |hA.eigenvalues hn i - c| ≤ r) :
    ‖(A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)).toContinuousLinearMap.comp
        (hA.spectralProjection hn I).toContinuousLinearMap‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ hr ?_
  intro x
  have hxP :
      hA.spectralProjection hn I x ∈ hA.spectralSubspace hn I := by
    unfold spectralProjection
    exact Submodule.starProjection_apply_mem (hA.spectralSubspace hn I) x
  have hmain :
      ‖(A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) (hA.spectralProjection hn I x)‖ ≤
        r * ‖hA.spectralProjection hn I x‖ :=
    hA.norm_shifted_apply_le_of_mem_spectralSubspace hn hr hI hxP
  have hproj : ‖hA.spectralProjection hn I x‖ ≤ ‖x‖ := by
    unfold spectralProjection
    exact Submodule.norm_starProjection_apply_le (hA.spectralSubspace hn I) x
  exact hmain.trans (mul_le_mul_of_nonneg_left hproj hr)

/-- The spectral projection lands in its spectral subspace. -/
theorem spectralProjection_apply_mem {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) (x : E) :
    hA.spectralProjection hn I x ∈ hA.spectralSubspace hn I := by
  unfold spectralProjection
  exact Submodule.starProjection_apply_mem (hA.spectralSubspace hn I) x

/-- The range of a spectral projection is its spectral subspace. -/
theorem range_spectralProjection {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) :
    (hA.spectralProjection hn I).range = hA.spectralSubspace hn I := by
  unfold spectralProjection
  change
    LinearMap.range (((hA.spectralSubspace hn I).starProjection : E →L[𝕜] E) : E →ₗ[𝕜] E) =
      hA.spectralSubspace hn I
  exact Submodule.range_starProjection (hA.spectralSubspace hn I)

/-- A spectral projection fixes exactly the vectors in its spectral subspace. -/
theorem spectralProjection_eq_self_iff {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) {x : E} :
    hA.spectralProjection hn I x = x ↔ x ∈ hA.spectralSubspace hn I := by
  unfold spectralProjection
  exact Submodule.starProjection_eq_self_iff

/-- A spectral projection is contractive. -/
theorem norm_spectralProjection_le {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) :
    ‖(hA.spectralProjection hn I).toContinuousLinearMap‖ ≤ 1 := by
  unfold spectralProjection
  change ‖(hA.spectralSubspace hn I).starProjection‖ ≤ 1
  exact (hA.spectralSubspace hn I).starProjection_norm_le

/-- Pointwise contractivity of a spectral projection. -/
theorem norm_spectralProjection_apply_le {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) (x : E) :
    ‖hA.spectralProjection hn I x‖ ≤ ‖x‖ := by
  unfold spectralProjection
  exact Submodule.norm_starProjection_apply_le (hA.spectralSubspace hn I) x

/-- A centered self-adjoint operator preserves each spectral subspace. -/
theorem shifted_apply_mem_spectralSubspace {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) (c : ℝ) {x : E}
    (hx : x ∈ hA.spectralSubspace hn I) :
    (A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) x ∈
      hA.spectralSubspace hn I := by
  let S : Submodule 𝕜 E := hA.spectralSubspace hn I
  exact S.sub_mem (hA.map_mem_spectralSubspace hn I hx) (S.smul_mem (c : 𝕜) hx)

end LinearMap.IsSymmetric
