import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_5
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import ReasLib.Analysis.Convex.Conjugate.Exp
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_8425b420d8d3f50764e862a7



                                                                               

noncomputable section

                                                                                            

lemma recovered_0 (a b : ℝ) : inner ℝ a b = a * b := by
  first
  | exact _root_.Real.inner_apply
  | exact _root_.Real.inner_apply (a := a) (b := b)
  | solve | apply _root_.Real.inner_apply <;> assumption
  | solve | symm; apply _root_.Real.inner_apply <;> assumption

#print axioms recovered_0
alias «realInnerEqMul» := recovered_0

lemma recovered_1
    (y : ℝ) :
    ((fun x : ℝ ↦ (Real.exp x : EReal))∗) y =
      sSup (Set.range fun x : ℝ ↦ (((x * y - Real.exp x : ℝ)) : EReal)) := by
                                                                                         
  rw [conjugate_function_primal_apply, conjugate_function_apply]
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine Set.mem_range.mpr ⟨x, ?_⟩
    simp [InnerProductSpace.toDualMap_apply_apply, realInnerEqMul, mul_comm]
  · rintro ⟨x, rfl⟩
    refine Set.mem_range.mpr ⟨x, ?_⟩
    simp [InnerProductSpace.toDualMap_apply_apply, realInnerEqMul, mul_comm]
#print axioms recovered_1
alias «expConjugateObjective_eq_sSup» := recovered_1

lemma recovered_2
    {x y : ℝ} (hy : 0 < y) :
    (((x * y - Real.exp x : ℝ)) : EReal) ≤ ((y * Real.log y - y : ℝ) : EReal) := by
  first
  | exact _root_.expObjective_le_of_pos
  | exact _root_.expObjective_le_of_pos (x := x) (y := y) (hy := hy)
  | solve | apply _root_.expObjective_le_of_pos <;> assumption
  | solve | symm; apply _root_.expObjective_le_of_pos <;> assumption

#print axioms recovered_2
alias «expObjective_le_of_pos» := recovered_2

lemma recovered_3
    {y : ℝ} (hy : 0 < y) :
    ((fun x : ℝ ↦ (Real.exp x : EReal))∗) y = ((y * Real.log y - y : ℝ) : EReal) := by
                                                                                            
  rw [expConjugateObjective_eq_sSup]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro z ⟨x, rfl⟩
    exact expObjective_le_of_pos hy
  · refine le_sSup ?_
    refine Set.mem_range.mpr ⟨Real.log y, ?_⟩
    have hReal : Real.log y * y - Real.exp (Real.log y) = y * Real.log y - y := by
      rw [Real.exp_log hy]
      ring
    exact_mod_cast hReal
#print axioms recovered_3
alias «expConjugateObjective_eq_of_pos» := recovered_3

lemma recovered_4 :
    ((fun x : ℝ ↦ (Real.exp x : EReal))∗) 0 = (0 : EReal) := by
                                                                                   
  rw [expConjugateObjective_eq_sSup]
  refine sSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_
  · rintro a ⟨x, rfl⟩
    have hExpNonneg : 0 ≤ Real.exp x := le_of_lt (Real.exp_pos x)
    have hReal : x * 0 - Real.exp x ≤ 0 := by
      nlinarith
    change (((x * 0 - Real.exp x : ℝ)) : EReal) ≤ 0
    exact_mod_cast hReal
  · intro w hw
    obtain ⟨r, hwr, hr0⟩ := EReal.exists_between_coe_real hw
    have hrNeg : r < 0 := by
      exact_mod_cast hr0
    have hPos : 0 < (-r) / 2 := by
      linarith
    refine ⟨(((Real.log ((-r) / 2)) * 0 - Real.exp (Real.log ((-r) / 2)) : ℝ) : EReal),
      Set.mem_range.mpr ⟨Real.log ((-r) / 2), rfl⟩, ?_⟩
    have hrHalf : r < r / 2 := by
      linarith
    have hValue : (Real.log ((-r) / 2)) * 0 - Real.exp (Real.log ((-r) / 2)) = r / 2 := by
      rw [mul_zero, zero_sub, Real.exp_log hPos]
      ring
    calc
      w < (r : EReal) := hwr
      _ < ((r / 2 : ℝ) : EReal) := by
            exact_mod_cast hrHalf
      _ = (((Real.log ((-r) / 2)) * 0 - Real.exp (Real.log ((-r) / 2)) : ℝ) : EReal) := by
            exact_mod_cast hValue.symm
#print axioms recovered_4
alias «expConjugateObjective_eq_zero» := recovered_4

lemma recovered_5
    {y : ℝ} (hy : y < 0) :
    ((fun x : ℝ ↦ (Real.exp x : EReal))∗) y = ⊤ := by
                                                                                              
  rw [expConjugateObjective_eq_sSup]
  refine (sSup_eq_top).2 ?_
  intro b hb
  obtain ⟨r, hbr, _⟩ := EReal.exists_between_coe_real hb
  let x : ℝ := min (-1) ((r + 1) / y)
  refine ⟨(((x * y - Real.exp x : ℝ)) : EReal), Set.mem_range.mpr ⟨x, rfl⟩, ?_⟩
  have hy_ne : y ≠ 0 := ne_of_lt hy
  have hxyLower : r + 1 ≤ x * y := by
    have hMul : ((r + 1) / y) * y ≤ x * y :=
      mul_le_mul_of_nonpos_right (min_le_right _ _) (le_of_lt hy)
    have hDivMul : ((r + 1) / y) * y = r + 1 := by
      field_simp [hy_ne]
    simpa [hDivMul] using hMul
  have hx_lt_zero : x < 0 := by
    calc
      x ≤ -1 := min_le_left _ _
      _ < 0 := by norm_num
  have hExpLtOne : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx_lt_zero
  have hReal : r < x * y - Real.exp x := by
    have hStep : r ≤ x * y - 1 := by
      linarith
    have hImprove : x * y - 1 < x * y - Real.exp x := by
      linarith
    exact lt_of_le_of_lt hStep hImprove
  calc
    b < (r : EReal) := hbr
    _ < (((x * y - Real.exp x : ℝ)) : EReal) := by
          exact_mod_cast hReal
#print axioms recovered_5
alias «expConjugateObjective_eq_top_of_neg» := recovered_5

theorem recovered_6
    (y : ℝ) :
    ((fun x : ℝ ↦ (Real.exp x : EReal))∗) y =
      if 0 ≤ y then ((y * Real.log y - y : ℝ) : EReal) else ⊤ := by
                                                                                               
  by_cases hy : 0 ≤ y
  · by_cases hy0 : y = 0
    · subst hy0
      simp [expConjugateObjective_eq_zero]
    · have hyPos : 0 < y := lt_of_le_of_ne hy (by simpa [eq_comm] using hy0)
      simpa [hy] using expConjugateObjective_eq_of_pos hyPos
  · have hyNeg : y < 0 := lt_of_not_ge hy
    simpa [hy] using expConjugateObjective_eq_top_of_neg hyNeg
#print axioms recovered_6
alias «exp_conjugate_function_eq» := recovered_6

theorem recovered_7
    {y : ℝ} (hy : 0 ≤ y) :
    ((fun x : ℝ ↦ (Real.exp x : EReal))∗) y = ((y * Real.log y - y : ℝ) : EReal) := by
  simpa [hy] using exp_conjugate_function_eq y
#print axioms recovered_7
alias «exp_conjugate_function_eq_of_nonneg» := recovered_7

theorem recovered_8
    {y : ℝ} (hy : y < 0) :
    ((fun x : ℝ ↦ (Real.exp x : EReal))∗) y = ⊤ := by
  simpa [show ¬ 0 ≤ y from not_le.mpr hy] using exp_conjugate_function_eq y
#print axioms recovered_8
alias «exp_conjugate_function_eq_of_neg» := recovered_8


end


end Recovery_F_8425b420d8d3f50764e862a7
