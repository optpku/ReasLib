import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_1
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import ReasLib.Analysis.Convex.SupportFunction
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_bd508ed760240aa05f1bf6b2




                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                                
                                                     

lemma recovered_0 (B : Set E) (u p : E)
    (hsep : ∀ b ∈ B, inner ℝ u (b - p) ≤ 0) :
    σ[B] u ≤ (inner ℝ u p : EReal) := by
                                                                                         
  rw [support_function_eq_sSup]
  refine sSup_le ?_
  rintro _ ⟨b, hb, rfl⟩
  have hsub : inner ℝ u b - inner ℝ u p ≤ 0 := by
    simpa [inner_sub_right] using hsep b hb
  have hreal : inner ℝ u b ≤ inner ℝ u p := by
    linarith
  have hereal : ((inner ℝ u b : ℝ) : EReal) ≤ ((inner ℝ u p : ℝ) : EReal) := by
    exact_mod_cast hreal
  simpa using hereal
#print axioms recovered_0
alias «supportFunctionPrimal_le_of_inner_sub_nonpos» := recovered_0

lemma recovered_1 (A B : Set E) {x : E} (hxA : x ∈ A)
    (hxB : x ∉ B) (hB_nonempty : B.Nonempty) (hB_closed : IsClosed B) (hB_convex : Convex ℝ B) :
    ∃ u, σ[B] u < σ[A] u := by
                                                                                         
                                                                          
  obtain ⟨p, hpB, hpmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hB_nonempty hB_closed.isComplete hB_convex x
  let u : E := x - p
  have hsep : ∀ b ∈ B, inner ℝ u (b - p) ≤ 0 := by
    exact (norm_eq_iInf_iff_real_inner_le_zero hB_convex hpB).1 (by simpa [u] using hpmin)
  have hB_le : σ[B] u ≤ (inner ℝ u p : EReal) :=
    supportFunctionPrimal_le_of_inner_sub_nonpos B u p hsep
                                                         
  have hA_ge : (inner ℝ u x : EReal) ≤ σ[A] u := by
    simpa [support_function_primal_apply, InnerProductSpace.toDualMap_apply_apply] using
      (le_support_function_of_mem hxA (InnerProductSpace.toDualMap ℝ E u))
  have hx_ne_p : x ≠ p := by
    intro hxp
    exact hxB (hxp ▸ hpB)
  have hu_ne_zero : u ≠ 0 := by
    exact sub_ne_zero.mpr hx_ne_p
  have hu_sq_pos : 0 < ‖u‖ ^ (2 : ℕ) := by
    nlinarith [norm_pos_iff.mpr hu_ne_zero]
                                                                  
  have hinner : inner ℝ u x = inner ℝ u p + ‖u‖ ^ (2 : ℕ) := by
    calc
      inner ℝ u x = inner ℝ u (p + u) := by
        have hx_expr : x = p + u := by
          simp [u]
        rw [hx_expr]
      _ = inner ℝ u p + inner ℝ u u := by
        rw [inner_add_right]
      _ = inner ℝ u p + ‖u‖ ^ (2 : ℕ) := by
        simp
  have hp_lt_hx : inner ℝ u p < inner ℝ u x := by
    linarith
  have hcoef_lt : ((inner ℝ u p : ℝ) : EReal) < (inner ℝ u x : EReal) := by
    exact_mod_cast hp_lt_hx
  exact ⟨u, lt_of_le_of_lt hB_le (lt_of_lt_of_le hcoef_lt hA_ge)⟩
#print axioms recovered_1
alias «existsSupportFunctionGapOfMemNotMemClosedConvex» := recovered_1

lemma recovered_2
    (A B : Set E) (hB_closed : IsClosed B) (hB_convex : Convex ℝ B) (hσ : σ[A] = σ[B]) :
    A ⊆ B := by
  intro x hxA
  by_cases hB_nonempty : B.Nonempty
  · by_contra hxB
                                                                                             
    obtain ⟨u, hgap⟩ :=
      existsSupportFunctionGapOfMemNotMemClosedConvex A B hxA hxB hB_nonempty hB_closed hB_convex
    have hu_eq : σ[A] u = σ[B] u := congrArg (fun f : E → EReal ↦ f u) hσ
    have hself : σ[B] u < σ[B] u := by
      have hgap' := hgap
      rw [hu_eq] at hgap'
      exact hgap'
    exact lt_irrefl _ hself
  · have hB_empty : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hB_nonempty
                                                                             
    have hA_ne_bot : σ[A] (0 : E) ≠ ⊥ := by
      have hA_nonempty : A.Nonempty := ⟨x, hxA⟩
      simpa [support_function_primal_apply] using
        support_function_ne_bot A hA_nonempty (InnerProductSpace.toDualMap ℝ E (0 : E))
    have hzero_eq : σ[A] (0 : E) = σ[B] (0 : E) := congrArg (fun f : E → EReal ↦ f 0) hσ
    have hB_bot : σ[B] (0 : E) = ⊥ := by
      rw [hB_empty, support_function_primal_apply, support_function_apply]
      simp
    exact (hA_ne_bot (hzero_eq.trans hB_bot)).elim
#print axioms recovered_2
alias «subset_of_support_function_eq_of_closed_convex_right» := recovered_2

theorem recovered_3
    (A B : Set E) (hA_closed : IsClosed A) (hA_convex : Convex ℝ A)
    (hB_closed : IsClosed B) (hB_convex : Convex ℝ B) :
    A = B ↔ σ[A] = σ[B] := by
  constructor
  ·                                                       
    intro hAB
    subst hAB
    rfl
  ·                                                                                         
                                                                                    
    intro hσ
    apply Set.Subset.antisymm
    · exact subset_of_support_function_eq_of_closed_convex_right A B hB_closed hB_convex hσ
    · exact subset_of_support_function_eq_of_closed_convex_right B A hA_closed hA_convex hσ.symm
#print axioms recovered_3
alias «eq_iff_support_function_eq_of_closed_convex» := recovered_3

theorem recovered_4
    (A B : Set E) (hA_closed : IsClosed A) (hA_convex : Convex ℝ A)
    (hB_closed : IsClosed B) (hB_convex : Convex ℝ B)
    (hσ : σ[A] = σ[B]) :
    A = B := (eq_iff_support_function_eq_of_closed_convex
    A B hA_closed hA_convex hB_closed hB_convex).2 hσ
#print axioms recovered_4
alias «eq_of_support_function_eq_of_closed_convex» := recovered_4
end



end Recovery_F_bd508ed760240aa05f1bf6b2
