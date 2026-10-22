import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap01.section03
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_88e7a230f86e60330ed55b27

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



open scoped BigOperators

section Chap01
section Section03

                      
                                                    
                                    
                                                
                                        
                                              
                                                

theorem recovered_0 (x y : ℝ) :
    (0 ≤ |x| ∧ (|x| = 0 ↔ x = 0)) ∧
      (|-x| = |x|) ∧
      (|x * y| = |x| * |y|) ∧
      (|x| ^ 2 = x ^ 2) ∧
      (|x| ≤ y ↔ (-y ≤ x ∧ x ≤ y)) ∧
      (-|x| ≤ x ∧ x ≤ |x|) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨abs_nonneg x, by simp⟩
  · simp [abs_neg]
  · simp [abs_mul]
  · simp [pow_two]
  · simpa using (abs_le : |x| ≤ y ↔ -y ≤ x ∧ x ≤ y)
  · have h : |x| ≤ |x| := le_rfl
    exact abs_le.mp h
#print axioms recovered_0
alias «abs_basic_properties» := recovered_0

theorem recovered_1 (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  simpa using abs_add_le x y
#print axioms recovered_1
alias «real_abs_add_le» := recovered_1

theorem recovered_2 (x y : ℝ) : |(|x| - |y|)| ≤ |x - y| := by
  simpa using (abs_abs_sub_abs_le_abs_sub x y)
#print axioms recovered_2
alias «real_abs_abs_sub_abs_le» := recovered_2

theorem recovered_3 (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa [sub_eq_add_neg, abs_neg] using (real_abs_add_le x (-y))
#print axioms recovered_3
alias «real_abs_sub_le» := recovered_3

theorem recovered_4 {n : ℕ} (f : Fin n → ℝ) :
    |∑ i, f i| ≤ ∑ i, |f i| := by
  classical
  simpa using (Finset.abs_sum_le_sum_abs (f := f) (s := Finset.univ))
#print axioms recovered_4
alias «real_abs_sum_le_sum_abs» := recovered_4

lemma recovered_5 {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 5) :
    |x| ≤ 5 := by
  have hx_neg5 : (-5 : ℝ) ≤ x := by linarith [hx.1]
  exact (abs_le.mpr ⟨hx_neg5, hx.2⟩)
#print axioms recovered_5
alias «abs_x_le_five_of_mem_interval» := recovered_5

lemma recovered_6 (x : ℝ) :
    |x ^ 2 - 9 * x + 1| ≤ |x| ^ 2 + 9 * |x| + 1 := by
  have h1 : |x ^ 2 - 9 * x + 1| ≤ |x ^ 2 - 9 * x| + |1| := by
    simpa using real_abs_add_le (x ^ 2 - 9 * x) (1 : ℝ)
  have h2 : |x ^ 2 - 9 * x| ≤ |x ^ 2| + 9 * |x| := by
    have h := real_abs_add_le (x ^ 2) (-9 * x)
    simpa [sub_eq_add_neg, abs_mul] using h
  have h3 : |x ^ 2 - 9 * x| + |1| ≤ |x ^ 2| + 9 * |x| + |1| := by
    nlinarith [h2]
  have habs : |x ^ 2| = |x| ^ 2 := by
    simp [pow_two, abs_mul]
  have h4 : |x ^ 2 - 9 * x + 1| ≤ |x| ^ 2 + 9 * |x| + 1 := by
    have : |x ^ 2| + 9 * |x| + |1| = |x| ^ 2 + 9 * |x| + 1 := by
      simp [habs]
    have h' := h1.trans h3
    simpa [this] using h'
  exact h4
#print axioms recovered_6
alias «abs_quad_le_linear_in_abs» := recovered_6

lemma recovered_7 {a : ℝ} (ha0 : 0 ≤ |a|) (ha : |a| ≤ 5) :
    |a| ^ 2 + 9 * |a| + 1 ≤ (71 : ℝ) := by
  nlinarith
#print axioms recovered_7
alias «poly_bound_at_abs_le_five» := recovered_7

lemma recovered_8 (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 5) :
    |x ^ 2 - 9 * x + 1| ≤ (71 : ℝ) := by
  have h_abs_le : |x| ≤ 5 := abs_x_le_five_of_mem_interval hx
  have hbound := abs_quad_le_linear_in_abs x
  have hfinal : |x| ^ 2 + 9 * |x| + 1 ≤ (71 : ℝ) :=
    poly_bound_at_abs_le_five (abs_nonneg _) h_abs_le
  exact hbound.trans hfinal
#print axioms recovered_8
alias «abs_quadratic_bound_on_interval» := recovered_8

def recovered_9 (D : Set ℝ) (f : D → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x : D, |f x| ≤ M

                                                                            
                                                                             
                                                                             
                                                     

theorem recovered_owner_equation_9 (D : Set ℝ) (f : D → ℝ) : recovered_9 (D := D) (f := f) = (_root_.Bornology.IsBounded (Set.range f)) := by
  apply propext
  rw [isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro y ⟨x, rfl⟩
    simpa [Real.norm_eq_abs] using hM x
  · rintro ⟨M, hM⟩
    exact ⟨M, fun x => by simpa [Real.norm_eq_abs] using hM (f x) ⟨x, rfl⟩⟩
#print axioms recovered_owner_equation_9
#print axioms recovered_9
abbrev isBoundedOnReal (D : Set ℝ) (f : D → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x : D, |f x| ≤ M

                                                                            
                                                                             
                                                                             
                                                     

lemma recovered_10 {D : Set ℝ} (hD : D.Nonempty) {f g : D → ℝ}
    (hf : isBoundedOnReal D f) (hg : isBoundedOnReal D g) (hfg : ∀ x : D, f x ≤ g x) :
    sSup (Set.range f) ≤ sSup (Set.range g) ∧ sInf (Set.range f) ≤ sInf (Set.range g) := by
  classical
  obtain ⟨x0, hx0⟩ := hD
  obtain ⟨Mf, hMf⟩ := hf
  obtain ⟨Mg, hMg⟩ := hg
  have hne_f : (Set.range f).Nonempty := ⟨f ⟨x0, hx0⟩, ⟨⟨x0, hx0⟩, rfl⟩⟩
  have hne_g : (Set.range g).Nonempty := ⟨g ⟨x0, hx0⟩, ⟨⟨x0, hx0⟩, rfl⟩⟩
  have hBdd_g : BddAbove (Set.range g) := by
    refine ⟨Mg, ?_⟩
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact (abs_le.mp (hMg x)).2
  have hBdd_f : BddBelow (Set.range f) := by
    refine ⟨-Mf, ?_⟩
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact (abs_le.mp (hMf x)).1
  refine ⟨?_, ?_⟩
  · refine csSup_le hne_f ?_
    intro y hy
    rcases hy with ⟨x, rfl⟩
    have hx : g x ∈ Set.range g := ⟨x, rfl⟩
    exact (hfg x).trans (le_csSup hBdd_g hx)
  · refine le_csInf hne_g ?_
    intro y hy
    rcases hy with ⟨x, rfl⟩
    have hx : sInf (Set.range f) ≤ f x := csInf_le hBdd_f ⟨x, rfl⟩
    exact hx.trans (hfg x)
#print axioms recovered_10
alias «sup_inf_monotone_on_nonempty» := recovered_10
end Section03
end Chap01



end Recovery_F_88e7a230f86e60330ed55b27
