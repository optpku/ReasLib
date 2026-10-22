import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Proposition_14_3
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import ReasLib.Analysis.Convex.StrongDualSubdifferential
import ReasLib.Analysis.Normed.StrongDual
import ReasLib.Topology.Semicontinuity.EReal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_fc5ba0e0d895a4c823730b4a




                                                                               

universe u

section

open Filter
open scoped Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                
                                                                                         
                                                                                         
                                                               
                                                                                      
                                                                                                
                                          

private lemma recovered_0
    (h : E → EReal) (hclosed : LowerSemicontinuous h) {b : ℕ → E} {bBar : E}
    (hb : Tendsto b atTop (𝓝 bBar)) :
    h bBar ≤ Filter.liminf (fun k ↦ h (b k)) atTop := by
  first
  | exact _root_.lowerSemicontinuous_value_le_liminf_along_sequence
  | exact _root_.lowerSemicontinuous_value_le_liminf_along_sequence (h := h) (hclosed := hclosed) (b := b) (bBar := bBar) (hb := hb)
  | solve | apply _root_.lowerSemicontinuous_value_le_liminf_along_sequence <;> assumption
  | solve | symm; apply _root_.lowerSemicontinuous_value_le_liminf_along_sequence <;> assumption

#print axioms recovered_0
alias «lowerSemicontinuous_value_le_liminf_along_sequence» := recovered_0

lemma recovered_1
    (a : ℕ → StrongDual ℝ E) (b : ℕ → E) {aBar : StrongDual ℝ E} {bBar z : E}
    (ha : Tendsto a atTop (𝓝 aBar)) (hb : Tendsto b atTop (𝓝 bBar)) :
    Tendsto (fun k ↦ (((a k) (z - b k) : ℝ) : EReal)) atTop
      (𝓝 (((aBar (z - bBar) : ℝ) : EReal))) := by
  first
  | exact _root_.tendsto_subgradient_pairing_ereal
  | exact _root_.tendsto_subgradient_pairing_ereal (a := a) (b := b) (aBar := aBar) (bBar := bBar) (z := z) (ha := ha) (hb := hb)
  | solve | apply _root_.tendsto_subgradient_pairing_ereal <;> assumption
  | solve | symm; apply _root_.tendsto_subgradient_pairing_ereal <;> assumption

#print axioms recovered_1
alias «tendsto_subgradient_pairing_ereal» := recovered_1

lemma recovered_2
    (h : E → EReal) {x z : E} {g : StrongDual ℝ E}
    (hg : g ∈ ∂ₛ h(x)) (hz : z ∈ effective_domain h) :
    h x + (((g (z - x) : ℝ) : EReal)) ≤ h z := by
  first
  | exact _root_.pointwise_subgradient_bound_on_effective_domain
  | exact _root_.pointwise_subgradient_bound_on_effective_domain (h := h) (x := x) (z := z) (g := g) (hg := hg) (hz := hz)
  | solve | apply _root_.pointwise_subgradient_bound_on_effective_domain <;> assumption
  | solve | symm; apply _root_.pointwise_subgradient_bound_on_effective_domain <;> assumption

#print axioms recovered_2
alias «pointwise_subgradient_bound_on_effective_domain» := recovered_2

private lemma recovered_3
    {u : ℕ → EReal} {c : EReal} (huc : ∀ᶠ k in atTop, u k ≤ c) :
    Filter.liminf u atTop ≤ c := by
                                                                              
  exact Filter.liminf_le_of_le (f := atTop) (u := u) (a := c) (hf := by isBoundedDefault)
    fun b hb ↦ by
    rcases (hb.and huc).exists with ⟨k, hbk, hkc⟩
    exact le_trans hbk hkc
#print axioms recovered_3
alias «liminf_le_constant_of_eventually_le_ereal» := recovered_3

lemma recovered_4
    (h : E → EReal) (hclosed : LowerSemicontinuous h) (a : ℕ → StrongDual ℝ E) (b : ℕ → E)
    {aBar : StrongDual ℝ E} {bBar z : E}
    (ha : Tendsto a atTop (𝓝 aBar))
    (hb : Tendsto b atTop (𝓝 bBar)) :
    h bBar + (((aBar (z - bBar) : ℝ) : EReal)) ≤
      Filter.liminf (fun k ↦ h (b k) + (((a k) (z - b k) : ℝ) : EReal)) atTop := by
  first
  | exact _root_.limit_support_liminf_lower_bound
  | exact _root_.limit_support_liminf_lower_bound (h := h) (hclosed := hclosed) (a := a) (b := b) (aBar := aBar) (bBar := bBar) (z := z) (ha := ha) (hb := hb)
  | solve | apply _root_.limit_support_liminf_lower_bound <;> assumption
  | solve | symm; apply _root_.limit_support_liminf_lower_bound <;> assumption

#print axioms recovered_4
alias «limit_support_liminf_lower_bound» := recovered_4

lemma recovered_5
    (h : E → EReal) (hclosed : LowerSemicontinuous h) (a : ℕ → StrongDual ℝ E) (b : ℕ → E)
    {aBar : StrongDual ℝ E} {bBar z : E}
    (hsub : ∀ k : ℕ, a k ∈ ∂ₛ h(b k))
    (ha : Tendsto a atTop (𝓝 aBar))
    (hb : Tendsto b atTop (𝓝 bBar))
    (hz : z ∈ effective_domain h) :
    h bBar + (((aBar (z - bBar) : ℝ) : EReal)) ≤ h z := by
  first
  | exact _root_.limit_subgradient_inequality_on_effective_domain
  | exact _root_.limit_subgradient_inequality_on_effective_domain (h := h) (hclosed := hclosed) (a := a) (b := b) (aBar := aBar) (bBar := bBar) (z := z) (hsub := hsub) (ha := ha) (hb := hb) (hz := hz)
  | solve | apply _root_.limit_subgradient_inequality_on_effective_domain <;> assumption
  | solve | symm; apply _root_.limit_subgradient_inequality_on_effective_domain <;> assumption

#print axioms recovered_5
alias «limit_subgradient_inequality_on_effective_domain» := recovered_5

lemma recovered_6
    (h : E → EReal) (hclosed : LowerSemicontinuous h) (a : ℕ → StrongDual ℝ E) (b : ℕ → E)
    {aBar : StrongDual ℝ E} {bBar : E}
    (hsub : ∀ k : ℕ, a k ∈ ∂ₛ h(b k))
    (ha : Tendsto a atTop (𝓝 aBar))
    (hb : Tendsto b atTop (𝓝 bBar)) :
    bBar ∈ effective_domain h := by
  first
  | exact _root_.limit_basepoint_mem_effective_domain
  | exact _root_.limit_basepoint_mem_effective_domain (h := h) (hclosed := hclosed) (a := a) (b := b) (aBar := aBar) (bBar := bBar) (hsub := hsub) (ha := ha) (hb := hb)
  | solve | apply _root_.limit_basepoint_mem_effective_domain <;> assumption
  | solve | symm; apply _root_.limit_basepoint_mem_effective_domain <;> assumption

#print axioms recovered_6
alias «limit_basepoint_mem_effective_domain» := recovered_6

theorem recovered_7
    (h : E → EReal) (hclosed : LowerSemicontinuous h) (a : ℕ → StrongDual ℝ E) (b : ℕ → E)
    {aBar : StrongDual ℝ E} {bBar : E}
    (hsub : ∀ k : ℕ, a k ∈ ∂ₛ h(b k))
    (ha : Tendsto a atTop (𝓝 aBar))
    (hb : Tendsto b atTop (𝓝 bBar)) :
    aBar ∈ ∂ₛ h(bBar) := by
  first
  | exact _root_.mem_strongDualSubdifferential_of_tendsto_subgradient_sequences
  | exact _root_.mem_strongDualSubdifferential_of_tendsto_subgradient_sequences (h := h) (hclosed := hclosed) (a := a) (b := b) (aBar := aBar) (bBar := bBar) (hsub := hsub) (ha := ha) (hb := hb)
  | solve | apply _root_.mem_strongDualSubdifferential_of_tendsto_subgradient_sequences <;> assumption
  | solve | symm; apply _root_.mem_strongDualSubdifferential_of_tendsto_subgradient_sequences <;> assumption

#print axioms recovered_7
alias «mem_strongDualSubdifferential_of_tendsto_subgradient_sequences» := recovered_7
end



end Recovery_F_fc5ba0e0d895a4c823730b4a
