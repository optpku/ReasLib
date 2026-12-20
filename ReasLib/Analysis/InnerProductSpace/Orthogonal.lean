/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Orthogonal complements and decompositions

Orthogonality to a span can be tested on its generators. In a real
submodule, a fixed sign for all the inner products already forces them
to vanish, since the submodule contains each vector and its negative.
For a finite basis, the orthogonal complement is the intersection of
the kernels of the inner-product functionals of the basis vectors.

The complement of a join is the intersection of the complements. In a
real Hilbert space, a subspace is closed exactly when it equals its double
orthogonal complement, and each vector splits uniquely into a component
in a closed submodule and a component in its complement. The module also
gives the squared-norm identity for finite orthogonal basis sums.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapters 6 and 7.
* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 7.
-/

public section

namespace Submodule

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open scoped RealInnerProductSpace

/-- A vector belongs to the orthogonal complement of a real submodule if and only if its
inner products with every vector of the submodule are nonpositive. -/
lemma forall_inner_nonpos_iff_mem_orthogonal (C : Submodule ℝ H) {u : H} :
    (∀ x ∈ C, ⟪x, u⟫ ≤ 0) ↔ u ∈ Cᗮ := by
  rw [C.mem_orthogonal u]
  constructor
  · intro hu x hx
    -- Test the inequality on both `x` and `-x` to force the inner product to vanish.
    have hnonneg : 0 ≤ ⟪x, u⟫ := by
      simpa [inner_neg_left] using hu (-x) (C.neg_mem hx)
    exact le_antisymm (hu x hx) hnonneg
  · intro hu x hx
    exact (hu x hx).le

/-- A vector belongs to the orthogonal complement of a real submodule if and only if its
inner products with every vector of the submodule are nonnegative. -/
lemma forall_inner_nonneg_iff_mem_orthogonal (C : Submodule ℝ H) {u : H} :
    (∀ x ∈ C, 0 ≤ ⟪x, u⟫) ↔ u ∈ Cᗮ := by
  rw [C.mem_orthogonal u]
  constructor
  · intro hu x hx
    -- Test the inequality on both `x` and `-x` to force the inner product to vanish.
    have hnonpos : ⟪x, u⟫ ≤ 0 := by
      simpa [inner_neg_left] using hu (-x) (C.neg_mem hx)
    exact le_antisymm hnonpos (hu x hx)
  · intro hu x hx
    exact (hu x hx).ge

/-- Orthogonality to generators is sufficient over either scalar field. -/
theorem mem_orthogonal_span_iff_inner_eq_zero {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {C : Set E} {u : E} :
    u ∈ (Submodule.span 𝕜 C)ᗮ ↔ ∀ x ∈ C, inner 𝕜 x u = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hu x hx
    exact hu x (Submodule.subset_span hx)
  · intro hu x hx
    refine Submodule.span_induction
      (fun x hx ↦ hu x hx)
      (by simp)
      (fun x y _ _ hx hy ↦ by simp [inner_add_left, hx, hy])
      (fun a x _ hx ↦ by simp [inner_smul_left, hx])
      hx

/-- In a real inner product space, a vector lies in the orthogonal complement of the
linear span of a set if and only if its inner product with every generator vanishes. -/
theorem mem_orthogonal_span_iff {C : Set H} {u : H} :
    u ∈ (Submodule.span ℝ C)ᗮ ↔ ∀ x ∈ C, inner ℝ x u = 0 := by
  exact mem_orthogonal_span_iff_inner_eq_zero

/-- In a real inner product space of rank greater than one, the orthogonal complement of the
line spanned by a nonzero vector `u` contains a nonzero vector. -/
theorem exists_ne_zero_mem_orthogonal_span_singleton_of_one_lt_rank {u : H} (hu : u ≠ 0)
    (h_dim : 1 < Module.rank ℝ H) :
    ∃ x : H, x ≠ 0 ∧ x ∈ (ℝ ∙ u)ᗮ := by
  obtain ⟨y, hy⟩ : ∃ y, LinearIndependent ℝ ![u, y] :=
    exists_linearIndependent_pair_of_one_lt_rank h_dim hu
  let c : ℝ := ⟪y, u⟫ / ‖u‖ ^ 2
  let z : H := y - c • u
  have hz_lin : LinearIndependent ℝ ![u, z] := by
    -- Subtracting a scalar multiple of `u` preserves independence of the pair.
    simpa only [z, sub_eq_add_neg, neg_smul, add_comm y] using
      (LinearIndependent.pair_add_smul_right_iff (x := u) (y := y) (c := -c)).2 hy
  have hz_ne : z ≠ 0 := hz_lin.ne_zero (1 : Fin 2)
  have hu_sq_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hz_orth : z ∈ (ℝ ∙ u)ᗮ := by
    rw [mem_orthogonal_singleton_iff_inner_left]
    change ⟪y - c • u, u⟫ = 0
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hu_sq_ne).symm
  exact ⟨z, hz_ne, hz_orth⟩

/-- In a real inner product space, the orthogonal complement of the join of two submodules
is the meet of their orthogonal complements. -/
theorem orthogonal_sup_eq_inf (K₁ K₂ : Submodule ℝ H) :
    (K₁ ⊔ K₂)ᗮ = K₁ᗮ ⊓ K₂ᗮ :=
  (Submodule.inf_orthogonal K₁ K₂).symm

/-- The zero set of the inner-product functional with fixed normal `p` is the carrier of
the orthogonal complement of the span of `p`. -/
theorem inner_zero_set_eq_orthogonal_span_singleton (𝕜 : Type*) [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (p : E) :
    {x : E | inner 𝕜 p x = 0} = ((𝕜 ∙ p)ᗮ : Set E) := by
  ext x
  exact mem_orthogonal_singleton_iff_inner_right.symm

end Submodule

namespace Set

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A linear subspace of a complete real inner product space is closed if and only if
it equals its double orthogonal complement. -/
theorem isClosed_iff_orthogonal_orthogonal_eq (K : Submodule ℝ H) :
    IsClosed (K : Set H) ↔ Kᗮᗮ = K := by
  rw [Submodule.orthogonal_orthogonal_eq_closure]
  constructor
  · exact IsClosed.submodule_topologicalClosure_eq
  · intro hclosure
    simpa only [hclosure] using Submodule.isClosed_topologicalClosure K

end Set

namespace ClosedSubmodule

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- In a complete real inner product space, every vector is the sum of a unique ordered pair
of vectors from a closed submodule and its orthogonal complement, respectively. -/
theorem existsUnique_add_orthogonal (W : ClosedSubmodule ℝ V) (x : V) :
    ∃! yz : W × Wᗮ, (yz.1 : V) + (yz.2 : V) = x := by
  exact Submodule.existsUnique_add_of_isCompl_prod W.toSubmodule.isCompl_orthogonal x

end ClosedSubmodule

open scoped BigOperators InnerProductSpace

section OrthogonalSums

open Submodule

variable {𝕜 ι H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {v : ι → H}

/-- Orthogonality passes to the individual spans, even for zero vectors. -/
theorem Pairwise.orthogonalFamily_span (hv : Pairwise fun i j => inner 𝕜 (v i) (v j) = 0) :
    OrthogonalFamily 𝕜 (fun i => ↥(𝕜 ∙ v i)) (fun i => (𝕜 ∙ v i).subtypeₗᵢ) := by
  rintro i j hij ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := mem_span_singleton.mp hy
  change inner 𝕜 (a • v i) (b • v j) = 0
  rw [inner_smul_left, inner_smul_right, hv hij, mul_zero, mul_zero]

theorem Pairwise.norm_sum_sq (hv : Pairwise fun i j => inner 𝕜 (v i) (v j) = 0)
    (s : Finset ι) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 :=
  hv.orthogonalFamily_span.norm_sum (fun i => ⟨v i, mem_span_singleton_self _⟩) s

theorem Pairwise.summable_iff_norm_sq [CompleteSpace H]
    (hv : Pairwise fun i j => inner 𝕜 (v i) (v j) = 0) :
    Summable v ↔ Summable fun i => ‖v i‖ ^ 2 :=
  hv.orthogonalFamily_span.summable_iff_norm_sq_summable
    (fun i => ⟨v i, mem_span_singleton_self _⟩)

end OrthogonalSums

namespace Module.Basis

variable {n : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (b : Basis (Fin n) ℝ E)

/-- For an orthogonal real basis, the squared norm of a linear combination is the sum
of the squared norms of the scaled basis vectors. -/
lemma norm_sum_smul_sq_of_orthogonal
    (horth : ∀ i j : Fin n, i ≠ j → ⟪b i, b j⟫_ℝ = 0)
    (c : Fin n → ℝ) :
    ‖∑ i, c i • b i‖ ^ 2 = ∑ i, ‖c i • b i‖ ^ 2 := by
  refine Pairwise.norm_sum_sq (𝕜 := ℝ) (v := fun i => c i • b i) ?_ Finset.univ
  intro i j hij
  rw [inner_smul_left, inner_smul_right, horth i j hij, mul_zero, mul_zero]

end Module.Basis

section BasisOrthogonality

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {ι : Type*}

/-- If a vector is orthogonal to every vector of a finite basis of a submodule, it is
orthogonal to every vector in the submodule. -/
theorem Module.Basis.inner_eq_zero_of_forall_inner_eq_zero [Finite ι]
    {L : Submodule 𝕜 E} (b : Module.Basis ι 𝕜 L) {x : E}
    (hx : ∀ i, inner 𝕜 (b i : E) x = 0) : ∀ y : L, inner 𝕜 (y : E) x = 0 := by
  have h : (innerSL 𝕜 x).toLinearMap.comp L.subtype = 0 := by
    apply b.ext
    intro i
    change inner 𝕜 x (b i : E) = 0
    exact inner_eq_zero_symm.mp (hx i)
  intro y
  apply inner_eq_zero_symm.mp
  exact LinearMap.congr_fun h y

/-- A vector belongs to the orthogonal complement of a submodule exactly when its inner
product against each vector of the given finite basis vanishes. -/
theorem Submodule.mem_orthogonal_iff_inner_basis_eq_zero [Finite ι]
    (L : Submodule 𝕜 E) (b : Module.Basis ι 𝕜 L) (x : E) :
    x ∈ Lᗮ ↔ ∀ i, inner 𝕜 (b i : E) x = 0 := by
  constructor
  · intro hx i
    exact (L.mem_orthogonal x).mp hx _ (b i).property
  · intro hx
    rw [Submodule.mem_orthogonal]
    intro y hy
    exact b.inner_eq_zero_of_forall_inner_eq_zero hx ⟨y, hy⟩

/-- The orthogonal complement of a submodule is the intersection of the kernels of the
linear forms taking the inner product against each vector of the given finite basis. -/
theorem Submodule.orthogonal_eq_iInf_ker_inner_basis [Finite ι]
    (L : Submodule 𝕜 E) (b : Module.Basis ι 𝕜 L) :
    Lᗮ = ⨅ i, LinearMap.ker (innerSL 𝕜 (b i : E)).toLinearMap := by
  ext x
  rw [L.mem_orthogonal_iff_inner_basis_eq_zero b]
  simp [LinearMap.mem_ker]

end BasisOrthogonality
