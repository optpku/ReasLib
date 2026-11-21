module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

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

end ReasLib.GramSchmidt
