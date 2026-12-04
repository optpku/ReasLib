/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Tactic.FieldSimp

/-!
# Gram–Schmidt orthogonalization

Adding to each vector of a finite real basis a combination of its predecessors
preserves the spans of all initial segments and the Gram–Schmidt vectors.
Restriction to an initial segment also commutes with Gram–Schmidt.

The diagonal coordinates of the input basis in the resulting orthonormal basis
are the norms of the unnormalized Gram–Schmidt vectors. Their product gives
the absolute determinant of the input basis in any orthonormal reference basis.
-/

@[expose] public section

open InnerProductSpace Module Set Submodule

universe u

namespace ReasLib.GramSchmidt

variable {n : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A triangular update keeps each updated earlier basis vector inside the corresponding original prefix span. -/
lemma updatedBasisVectorMemOriginalPrefixSpan
    (B B' : Basis (Fin n) ℝ E)
    (hstep : ∀ j, B' j - B j ∈ span ℝ (B '' Iio j))
    {i j : Fin n} (hij : i < j) :
    B' i ∈ span ℝ (B '' Iio j) := by
  have hdiff : B' i - B i ∈ span ℝ (B '' Iio j) := by
    exact (span_mono (image_mono <| Iio_subset_Iio hij.le)) (hstep i)
  have hbase : B i ∈ span ℝ (B '' Iio j) := subset_span ⟨i, hij, rfl⟩
  simpa [add_comm] using Submodule.add_mem (span ℝ (B '' Iio j)) hdiff hbase

/-- Under a triangular update, each original earlier basis vector lies in the updated prefix span. -/
lemma originalBasisVectorMemUpdatedPrefixSpan
    (B B' : Basis (Fin n) ℝ E)
    (hstep : ∀ j, B' j - B j ∈ span ℝ (B '' Iio j))
    {i j : Fin n} (hij : i < j) :
    B i ∈ span ℝ (B' '' Iio j) := by
  let P : Fin n → Prop := fun i => ∀ j : Fin n, i < j → B i ∈ span ℝ (B' '' Iio j)
  have haux : ∀ i : Fin n, P i := by
    intro i
    refine wellFounded_lt.induction i ?_
    intro i ih j hij
    have hbase : B' i ∈ span ℝ (B' '' Iio j) := subset_span ⟨i, hij, rfl⟩
    have hcorr : B' i - B i ∈ span ℝ (B' '' Iio j) := by
      refine (span_le.2 ?_) (hstep i)
      intro x hx
      rcases hx with ⟨k, hk, rfl⟩
      exact ih k hk j (hk.trans hij)
    simpa using Submodule.sub_mem (span ℝ (B' '' Iio j)) hbase hcorr
  exact haux i j hij

/-- A triangular update preserves the span of the original and updated basis prefixes. -/
lemma prefixSpanEqOfStepOneUpdate
    (B B' : Basis (Fin n) ℝ E)
    (hstep : ∀ j, B' j - B j ∈ span ℝ (B '' Iio j))
    (j : Fin n) :
    span ℝ (B '' Iio j) = span ℝ (B' '' Iio j) := by
  apply le_antisymm
  · refine span_le.2 ?_
    intro x hx
    rcases hx with ⟨i, hij, rfl⟩
    exact originalBasisVectorMemUpdatedPrefixSpan B B' hstep hij
  · refine span_le.2 ?_
    intro x hx
    rcases hx with ⟨i, hij, rfl⟩
    exact updatedBasisVectorMemOriginalPrefixSpan B B' hstep hij

/-- For a basis vector, the Gram–Schmidt correction lies in the preceding input prefix span. -/
lemma basisVectorSubGramSchmidtMemPrefixSpan
    (C : Basis (Fin n) ℝ E) (j : Fin n) :
    C j - gramSchmidt ℝ C j ∈ span ℝ (C '' Iio j) := by
  have hsum :
      ∑ i ∈ Iio j, (ℝ ∙ gramSchmidt ℝ C i).starProjection (C j) ∈
        span ℝ (gramSchmidt ℝ C '' Iio j) := by
    refine Submodule.sum_mem _ ?_
    intro i hi
    have hgen : gramSchmidt ℝ C i ∈ span ℝ (gramSchmidt ℝ C '' Iio j) := by
      exact subset_span ⟨i, by simpa using hi, rfl⟩
    have hle : ℝ ∙ gramSchmidt ℝ C i ≤ span ℝ (gramSchmidt ℝ C '' Iio j) := by
      exact (Submodule.span_singleton_le_iff_mem _ _).2 hgen
    exact hle <| Submodule.starProjection_apply_mem (ℝ ∙ gramSchmidt ℝ C i) (C j)
  have hdecomp :
      C j - gramSchmidt ℝ C j =
        ∑ i ∈ Iio j, (ℝ ∙ gramSchmidt ℝ C i).starProjection (C j) := by
    rw [sub_eq_iff_eq_add']
    simpa [add_comm, add_left_comm, add_assoc] using gramSchmidt_def' ℝ C j
  have hmem : C j - gramSchmidt ℝ C j ∈ span ℝ (gramSchmidt ℝ C '' Iio j) := by
    rw [hdecomp]
    exact hsum
  rwa [span_gramSchmidt_Iio ℝ C j] at hmem

/-- Each Gram–Schmidt vector is orthogonal to the span of the earlier input basis vectors. -/
lemma gramSchmidtMemPrefixOrthogonal
    (C : Basis (Fin n) ℝ E) (j : Fin n) :
    gramSchmidt ℝ C j ∈ (span ℝ (C '' Iio j))ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro u hu
  rw [← span_gramSchmidt_Iio ℝ C j] at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨i, hi, rfl⟩
      rw [inner_eq_zero_symm]
      exact gramSchmidt_orthogonal ℝ C hi.ne
  | zero => simp
  | add x y hx hy hx0 hy0 => simp [inner_add_right, hx0, hy0]
  | smul a x hx hx0 => simp [inner_smul_right, hx0]

/-- A lower-triangular basis update preserves the Gram–Schmidt basis. -/
theorem basisReductionStepOnePreservesGramSchmidtBasis
    {n : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B B' : Basis (Fin n) ℝ E)
    (hstep : ∀ j, B' j - B j ∈ span ℝ (B '' Iio j)) :
    gramSchmidtBasis B = gramSchmidtBasis B' := by
  ext j
  let K : Submodule ℝ E := span ℝ (B '' Iio j)
  have hprefix : span ℝ (B '' Iio j) = span ℝ (B' '' Iio j) :=
    prefixSpanEqOfStepOneUpdate B B' hstep j
  have hstepj : B' j - B j ∈ K := by simpa [K] using hstep j
  have hcorrB : B j - gramSchmidt ℝ B j ∈ K := by
    simpa [K] using basisVectorSubGramSchmidtMemPrefixSpan B j
  have hcorrB' : B' j - gramSchmidt ℝ B' j ∈ K := by
    dsimp [K]
    rw [hprefix]
    exact basisVectorSubGramSchmidtMemPrefixSpan B' j
  have horthB : gramSchmidt ℝ B j ∈ Kᗮ := by
    simpa [K] using gramSchmidtMemPrefixOrthogonal B j
  have horthB' : gramSchmidt ℝ B' j ∈ Kᗮ := by
    dsimp [K]
    rw [hprefix]
    exact gramSchmidtMemPrefixOrthogonal B' j
  have hspan : gramSchmidt ℝ B' j - gramSchmidt ℝ B j ∈ K := by
    have hrewrite :
        gramSchmidt ℝ B' j - gramSchmidt ℝ B j =
          (B' j - B j) - (B' j - gramSchmidt ℝ B' j) + (B j - gramSchmidt ℝ B j) := by
      abel_nf
    rw [hrewrite]
    exact Submodule.add_mem K (Submodule.sub_mem K hstepj hcorrB') hcorrB
  have horth : gramSchmidt ℝ B' j - gramSchmidt ℝ B j ∈ Kᗮ :=
    Submodule.sub_mem Kᗮ horthB' horthB
  have hzero : gramSchmidt ℝ B' j - gramSchmidt ℝ B j = 0 := by
    have hmem : gramSchmidt ℝ B' j - gramSchmidt ℝ B j ∈ K ⊓ Kᗮ := ⟨hspan, horth⟩
    simpa [K.inf_orthogonal_eq_bot] using hmem
  simpa [coe_gramSchmidtBasis] using (sub_eq_zero.mp hzero).symm

/-- A lower-triangular basis update leaves the underlying Gram–Schmidt vector family unchanged. -/
theorem gramSchmidtEqOfStepOne
    {n : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B B' : Basis (Fin n) ℝ E)
    (hstep : ∀ j, B' j - B j ∈ span ℝ (B '' Iio j)) :
    gramSchmidt ℝ B = gramSchmidt ℝ B' := by
  simpa [coe_gramSchmidtBasis] using
    congrArg (fun b : Basis (Fin n) ℝ E ↦ (b : Fin n → E))
      (basisReductionStepOnePreservesGramSchmidtBasis B B' hstep)

/-- The `j`-th Gram-Schmidt vector pairs with `b j` by its norm square. -/
lemma inner_basis_eq_norm_sq
    (b : Basis (Fin n) ℝ E) (j : Fin n) :
    ⟪gramSchmidt ℝ b j, b j⟫_ℝ = ‖gramSchmidt ℝ b j‖ ^ 2 := by
  -- Expand `b j` into its Gram-Schmidt part plus earlier orthogonal directions.
  rw [gramSchmidt_def'' ℝ b j]
  simp only [inner_add_right, inner_sum, inner_smul_right]
  have hsum :
      ∑ i ∈ Finset.Iio j,
        (⟪gramSchmidt ℝ b i, b j⟫_ℝ / ‖gramSchmidt ℝ b i‖ ^ 2) *
          ⟪gramSchmidt ℝ b j, gramSchmidt ℝ b i⟫_ℝ = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hij : i < j := Finset.mem_Iio.mp hi
    simp [gramSchmidt_orthogonal ℝ b hij.ne']
  simp [hsum]

/-- The normalized Gram-Schmidt vector at index `i` pairs with `B i` by the
norm of the unnormalized Gram-Schmidt vector. -/
lemma normed_inner_basis_self_eq_norm
    {n : ℕ}
    (B : Basis (Fin n) ℝ E)
    (i : Fin n) :
    ⟪gramSchmidtNormed ℝ B i, B i⟫_ℝ = ‖gramSchmidt ℝ B i‖ := by
  have hg_ne : gramSchmidt ℝ B i ≠ 0 :=
    InnerProductSpace.gramSchmidt_ne_zero (𝕜 := ℝ) (f := B) i B.linearIndependent
  have hnorm_ne : ‖gramSchmidt ℝ B i‖ ≠ 0 := norm_ne_zero_iff.mpr hg_ne
  -- Normalize the diagonal Gram-Schmidt pairing by the norm of the Gram-Schmidt vector.
  calc
    ⟪gramSchmidtNormed ℝ B i, B i⟫_ℝ
        = (‖gramSchmidt ℝ B i‖ : ℝ)⁻¹ * ⟪gramSchmidt ℝ B i, B i⟫_ℝ := by
            simp [gramSchmidtNormed, inner_smul_left]
    _ = (‖gramSchmidt ℝ B i‖ : ℝ)⁻¹ * ‖gramSchmidt ℝ B i‖ ^ 2 := by
          rw [ReasLib.GramSchmidt.inner_basis_eq_norm_sq B i]
    _ = ‖gramSchmidt ℝ B i‖ := by
          rw [pow_two]
          field_simp [hnorm_ne]

open scoped BigOperators

/-- The diagonal coordinate in the Gram–Schmidt orthonormal basis is the norm of the
corresponding unnormalized Gram–Schmidt vector. -/
lemma orthonormalBasis_inner_self_eq_norm [FiniteDimensional ℝ E]
    (b : Basis (Fin n) ℝ E) (i : Fin n) :
    let ob := gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b
    ⟪ob i, b i⟫_ℝ = ‖gramSchmidtBasis b i‖ := by
  dsimp only
  have hne : gramSchmidt ℝ b i ≠ 0 := gramSchmidt_ne_zero i b.linearIndependent
  have hnormed : gramSchmidtNormed ℝ b i ≠ 0 := by simp [gramSchmidtNormed, hne]
  rw [gramSchmidtOrthonormalBasis_apply _ hnormed]
  simpa only [coe_gramSchmidtBasis] using normed_inner_basis_self_eq_norm b i

/-- The absolute determinant of a basis in any orthonormal reference basis equals the
product of the norms of its unnormalized Gram–Schmidt vectors. -/
theorem abs_det_eq_prod_norm [FiniteDimensional ℝ E]
    (e : OrthonormalBasis (Fin n) ℝ E) (b : Basis (Fin n) ℝ E) :
    |e.toBasis.det b| = ∏ i, ‖gramSchmidtBasis b i‖ := by
  let hdim := Module.finrank_eq_card_basis b
  let ob := gramSchmidtOrthonormalBasis hdim b
  have hchange : |e.toBasis.det ob| = 1 := by
    rcases e.det_to_matrix_orthonormalBasis_real ob with h | h <;> simp [h]
  have hdet : e.toBasis.det b = e.toBasis.det ob * ob.toBasis.det b := by
    have h := congrArg (fun f : (E [⋀^Fin n]→ₗ[ℝ] ℝ) ↦ f b)
      (e.toBasis.det.eq_smul_basis_det ob.toBasis)
    simpa only [AlternatingMap.smul_apply, smul_eq_mul, OrthonormalBasis.coe_toBasis] using h
  have hdiag : ∀ i, ⟪ob i, b i⟫_ℝ = ‖gramSchmidtBasis b i‖ :=
    orthonormalBasis_inner_self_eq_norm b
  rw [hdet, abs_mul, hchange, one_mul, show ob.toBasis.det b = ∏ i, ⟪ob i, b i⟫_ℝ from
    gramSchmidtOrthonormalBasis_det hdim b]
  simp_rw [hdiag]
  exact abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)

/-- Restricting a finite family to a closed initial interval commutes with Gram–Schmidt. -/
lemma gramSchmidt_restrict_finIic {n : ℕ} (w : Fin n → E) (j : Fin n)
    (i : Set.Iic j) :
    gramSchmidt ℝ (w ∘ ((↑) : Set.Iic j → Fin n)) i = gramSchmidt ℝ w i.1 := by
  -- Strong induction on the numeric index identifies the two predecessor sums.
  have haux : ∀ (m : ℕ) (hmn : m < n) (hmj : m ≤ j.val),
      gramSchmidt ℝ (w ∘ ((↑) : Set.Iic j → Fin n)) ⟨⟨m, hmn⟩, hmj⟩ =
        gramSchmidt ℝ w ⟨m, hmn⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro hmn hmj
        rw [gramSchmidt_def, gramSchmidt_def]
        congr 1
        apply Finset.sum_bij (fun k hk ↦ k.1)
        · intro k hk
          rw [Finset.mem_Iio] at hk ⊢
          exact hk
        · intro a ha b hb hab
          exact Subtype.ext hab
        · intro k hk
          let k' : Set.Iic j := ⟨k, (Finset.mem_Iio.mp hk).le.trans hmj⟩
          refine ⟨k', ?_, rfl⟩
          rw [Finset.mem_Iio] at hk ⊢
          exact hk
        · intro k hk
          change
            (ℝ ∙ gramSchmidt ℝ (w ∘ ((↑) : Set.Iic j → Fin n)) k).starProjection
                (w ⟨m, hmn⟩) =
              (ℝ ∙ gramSchmidt ℝ w k.1).starProjection (w ⟨m, hmn⟩)
          have hkm : k.1.val < m := by
            rw [Finset.mem_Iio] at hk
            exact hk
          rw [ih k.1.val hkm k.1.isLt k.2]
  exact haux i.1.val i.1.isLt i.2

/-- Gram–Schmidt at an index depends only on the input family through that index. -/
lemma gramSchmidt_eq_of_eqOn_Iic {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w : Fin n → E) (i : Fin n) (h : ∀ k, k ≤ i → v k = w k) :
    gramSchmidt ℝ v i = gramSchmidt ℝ w i := by
  -- Restrict both families to the common finite prefix and use pointwise equality there.
  let last : Set.Iic i := ⟨i, le_refl i⟩
  rw [← ReasLib.GramSchmidt.gramSchmidt_restrict_finIic v i last,
    ← ReasLib.GramSchmidt.gramSchmidt_restrict_finIic w i last]
  congr 1
  funext k
  exact h k.1 k.2

end ReasLib.GramSchmidt
