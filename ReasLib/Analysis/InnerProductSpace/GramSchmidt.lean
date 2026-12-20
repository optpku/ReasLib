/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import ReasLib.Analysis.InnerProductSpace.Orthogonal

/-!
# Gram–Schmidt orthogonalization

The diagonal pairing and contraction estimates hold for arbitrary real or
complex families, including dependent ones. In finite dimension a linearly
independent family has positive real diagonal coordinates in its normalized
basis.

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

namespace InnerProductSpace

variable (𝕜 : Type*) [RCLike 𝕜] {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [LinearOrder ι] [LocallyFiniteOrderBot ι]

theorem sub_gramSchmidt_mem_span_Iio (f : ι → E) (j : ι) :
    f j - gramSchmidt 𝕜 f j ∈ span 𝕜 (f '' Iio j) := by
  rw [← span_gramSchmidt_Iio 𝕜 f j, gramSchmidt_def 𝕜 f j, sub_sub_cancel]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hv : gramSchmidt 𝕜 f i ∈ span 𝕜 (gramSchmidt 𝕜 f '' Iio j) :=
    subset_span ⟨i, Finset.mem_Iio.mp hi, rfl⟩
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr hv (Submodule.starProjection_apply_mem _ _)

theorem gramSchmidt_mem_orthogonal_span_Iio (f : ι → E) (j : ι) :
    gramSchmidt 𝕜 f j ∈ (span 𝕜 (f '' Iio j))ᗮ := by
  apply mem_orthogonal_span_iff_inner_eq_zero.mpr
  rintro _ ⟨i, hij, rfl⟩
  exact inner_eq_zero_symm.mpr (gramSchmidt_inv_triangular 𝕜 f hij)

/-- The diagonal inner product records exactly the energy left after projection. -/
theorem gramSchmidt_inner_eq_norm_sq (f : ι → E) (i : ι) :
    inner 𝕜 (gramSchmidt 𝕜 f i) (f i) = (‖gramSchmidt 𝕜 f i‖ : 𝕜) ^ 2 := by
  have h := (mem_orthogonal' _ _).mp (gramSchmidt_mem_orthogonal_span_Iio 𝕜 f i) _
    (sub_gramSchmidt_mem_span_Iio 𝕜 f i)
  rwa [inner_sub_right, inner_self_eq_norm_sq_to_K, sub_eq_zero] at h

theorem norm_gramSchmidt_le (f : ι → E) (i : ι) :
    ‖gramSchmidt 𝕜 f i‖ ≤ ‖f i‖ := by
  rcases (norm_nonneg (gramSchmidt 𝕜 f i)).eq_or_lt with h | h
  · exact h.symm.trans_le (norm_nonneg _)
  have he := norm_inner_le_norm (𝕜 := 𝕜) (gramSchmidt 𝕜 f i) (f i)
  rw [gramSchmidt_inner_eq_norm_sq, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at he
  exact le_of_mul_le_mul_left he h

theorem gramSchmidtNormed_inner_eq_norm (f : ι → E) (i : ι) :
    inner 𝕜 (gramSchmidtNormed 𝕜 f i) (f i) = (‖gramSchmidt 𝕜 f i‖ : 𝕜) := by
  rw [gramSchmidtNormed, inner_smul_left, gramSchmidt_inner_eq_norm_sq,
    map_inv₀, RCLike.conj_ofReal, sq]
  by_cases h : (‖gramSchmidt 𝕜 f i‖ : 𝕜) = 0
  · simp [h]
  exact inv_mul_cancel_left₀ h _

variable {𝕜} [Fintype ι] [FiniteDimensional 𝕜 E] (h : finrank 𝕜 E = Fintype.card ι)

theorem gramSchmidtOrthonormalBasis_inner_eq_norm {f : ι → E}
    (hf : LinearIndependent 𝕜 f) (i : ι) :
    inner 𝕜 (gramSchmidtOrthonormalBasis h f i) (f i) = (‖gramSchmidt 𝕜 f i‖ : 𝕜) := by
  have hn : gramSchmidtNormed 𝕜 f i ≠ 0 := by
    simp [gramSchmidtNormed, gramSchmidt_ne_zero i hf]
  rw [gramSchmidtOrthonormalBasis_apply h hn, gramSchmidtNormed_inner_eq_norm]

theorem gramSchmidtOrthonormalBasis_det_eq_prod_norm [DecidableEq ι] {f : ι → E}
    (hf : LinearIndependent 𝕜 f) :
    (gramSchmidtOrthonormalBasis h f).toBasis.det f = ∏ i, (‖gramSchmidt 𝕜 f i‖ : 𝕜) := by
  rw [gramSchmidtOrthonormalBasis_det]
  exact Finset.prod_congr rfl fun i _ => gramSchmidtOrthonormalBasis_inner_eq_norm h hf i

end InnerProductSpace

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
  exact sub_gramSchmidt_mem_span_Iio ℝ C j

/-- Each Gram–Schmidt vector is orthogonal to the span of the earlier input basis vectors. -/
lemma gramSchmidtMemPrefixOrthogonal
    (C : Basis (Fin n) ℝ E) (j : Fin n) :
    gramSchmidt ℝ C j ∈ (span ℝ (C '' Iio j))ᗮ := by
  exact gramSchmidt_mem_orthogonal_span_Iio ℝ C j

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
  exact gramSchmidt_inner_eq_norm_sq ℝ b j

/-- The normalized Gram-Schmidt vector at index `i` pairs with `B i` by the
norm of the unnormalized Gram-Schmidt vector. -/
lemma normed_inner_basis_self_eq_norm
    {n : ℕ}
    (B : Basis (Fin n) ℝ E)
    (i : Fin n) :
    ⟪gramSchmidtNormed ℝ B i, B i⟫_ℝ = ‖gramSchmidt ℝ B i‖ := by
  exact gramSchmidtNormed_inner_eq_norm ℝ B i

open scoped BigOperators

/-- The diagonal coordinate in the Gram–Schmidt orthonormal basis is the norm of the
corresponding unnormalized Gram–Schmidt vector. -/
lemma orthonormalBasis_inner_self_eq_norm [FiniteDimensional ℝ E]
    (b : Basis (Fin n) ℝ E) (i : Fin n) :
    let ob := gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b
    ⟪ob i, b i⟫_ℝ = ‖gramSchmidtBasis b i‖ := by
  dsimp only
  rw [coe_gramSchmidtBasis]
  exact gramSchmidtOrthonormalBasis_inner_eq_norm _ b.linearIndependent i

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
    simpa only [smul_apply, smul_eq_mul, OrthonormalBasis.coe_toBasis] using h
  rw [hdet, abs_mul, hchange, one_mul,
    gramSchmidtOrthonormalBasis_det_eq_prod_norm hdim b.linearIndependent, coe_gramSchmidtBasis]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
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
