/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/FieldTheory/IntermediateField/Adjoin/Basic.lean
  StacksCore/FieldTheory/IntermediateField/Adjoin/Algebra.lean
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import ReasLib.Tactic.StacksAttribute

/-! # Degrees and suprema of intermediate fields -/

@[expose] public section

add_to_stacks 09GG "2, forward part" IntermediateField.adjoin.finiteDimensional

open IntermediateField

/-- The degree `[K⟮x⟯ : K]` equals the degree of the minimal polynomial of `x` over `K`, with
both sides equal to zero when `x` is not integral over `K`. Generalization of
`IntermediateField.adjoin.finrank`, which assumes `IsIntegral K x`. -/
theorem IntermediateField.finrank_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    (x : L) : Module.finrank K K⟮x⟯ = (minpoly K x).natDegree := by
  by_cases hx : IsIntegral K x
  · exact adjoin.finrank hx
  have hf : ¬ Module.Finite K K⟮x⟯ := fun _ ↦ by
    let y : K⟮x⟯ := ⟨x, subset_adjoin _ _ <| by simp⟩
    exact hx <| (Algebra.IsIntegral.isIntegral (R := K) y).map K⟮x⟯.val
  rw [Module.finrank_of_not_finite hf, minpoly.eq_zero hx, Polynomial.natDegree_zero]

add_to_stacks 09FZ "finitely generated field extension: correctness" IntermediateField.fg_top_iff

theorem IntermediateField.iSup_toSubalgebra_of_isAlgebraic
    {K L ι : Type*} [Finite ι] [Field K] [Field L] [Algebra K L]
    {E : ι → IntermediateField K L} [hE : ∀ i, Algebra.IsAlgebraic K (E i)] :
    (⨆ i, E i).toSubalgebra = ⨆ i, (E i).toSubalgebra := by
  classical
  have := Fintype.ofFinite ι
  simp_rw [← Finset.sup_univ_eq_iSup]
  generalize Finset.univ (α := ι) = s
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ _ ih => simp [sup_toSubalgebra_of_isAlgebraic_left, ih]
