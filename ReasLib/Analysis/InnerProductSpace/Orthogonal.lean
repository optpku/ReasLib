module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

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

/-- In a real inner product space, a vector lies in the orthogonal complement of the
linear span of a set if and only if its inner product with every generator vanishes. -/
theorem mem_orthogonal_span_iff {C : Set H} {u : H} :
    u ∈ (Submodule.span ℝ C)ᗮ ↔ ∀ x ∈ C, inner ℝ x u = 0 := by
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

end Submodule

namespace ClosedSubmodule

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- In a complete real inner product space, every vector is the sum of a unique ordered pair
of vectors from a closed submodule and its orthogonal complement, respectively. -/
theorem existsUnique_add_orthogonal (W : ClosedSubmodule ℝ V) (x : V) :
    ∃! yz : W × Wᗮ, (yz.1 : V) + (yz.2 : V) = x := by
  exact Submodule.existsUnique_add_of_isCompl_prod W.toSubmodule.isCompl_orthogonal x

end ClosedSubmodule

open scoped BigOperators InnerProductSpace

namespace Module.Basis

variable {n : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (b : Basis (Fin n) ℝ E)

/-- For an orthogonal real basis, the squared norm of a linear combination is the sum
of the squared norms of the scaled basis vectors. -/
lemma norm_sum_smul_sq_of_orthogonal
    (horth : ∀ i j : Fin n, i ≠ j → ⟪b i, b j⟫_ℝ = 0)
    (c : Fin n → ℝ) :
    ‖∑ i, c i • b i‖ ^ 2 = ∑ i, ‖c i • b i‖ ^ 2 := by
  classical
  -- Prove the identity on an arbitrary finite subset, then specialize to `univ`.
  have haux (s : Finset (Fin n)) :
      ‖Finset.sum s (fun i ↦ c i • b i)‖ ^ 2 =
        Finset.sum s (fun i ↦ ‖c i • b i‖ ^ 2) := by
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro i s hi hs
      have horth_sum : ⟪c i • b i, Finset.sum s (fun j ↦ c j • b j)⟫_ℝ = 0 := by
        -- Each new summand is orthogonal to the previous partial sum.
        rw [inner_sum]
        apply Finset.sum_eq_zero
        intro j hj
        have hij : i ≠ j := fun hij_eq => hi (hij_eq ▸ hj)
        simp [inner_smul_left, inner_smul_right, horth i j hij]
      calc
        ‖Finset.sum (insert i s) (fun j ↦ c j • b j)‖ ^ 2
            = ‖c i • b i + Finset.sum s (fun j ↦ c j • b j)‖ ^ 2 := by
                simp [hi]
        _ = ‖c i • b i‖ ^ 2 + ‖Finset.sum s (fun j ↦ c j • b j)‖ ^ 2 := by
              simpa [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth_sum
        _ = ‖c i • b i‖ ^ 2 + Finset.sum s (fun j ↦ ‖c j • b j‖ ^ 2) := by
              rw [hs]
        _ = Finset.sum (insert i s) (fun j ↦ ‖c j • b j‖ ^ 2) := by
              simp [hi]
  simpa using haux Finset.univ

end Module.Basis
