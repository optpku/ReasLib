import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_10
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import Mathlib.Topology.Instances.EReal.Lemmas
import ReasLib.Analysis.Convex.Continuous
import ReasLib.Analysis.Convex.Set
import ReasLib.Topology.Semicontinuity.EReal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3339ccd2fc1ae59be8f68e82

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




                                                                               

open scoped Topology

                                                                                                  
                                                                                                   
                                                                                                  
                                                                         

                                                                                                  
                                                                                                   
                                                                                               
                                                                                                   
                                                                                         
                                                                                              
                              

private lemma recovered_0
    {s : Set ℝ} (hs : Convex ℝ s) {x : ℝ} (_hx : x ∈ s) (hx_int : x ∉ interior s) :
    (∀ y ∈ s, x ≤ y) ∨ (∀ y ∈ s, y ≤ x) := by
  first
  | exact _root_.endpointOrder_of_mem_convex_not_mem_interior
  | exact _root_.endpointOrder_of_mem_convex_not_mem_interior (s := s) (hs := hs) (x := x) (_hx := _hx) (hx_int := hx_int)
  | solve | apply _root_.endpointOrder_of_mem_convex_not_mem_interior <;> assumption
  | solve | symm; apply _root_.endpointOrder_of_mem_convex_not_mem_interior <;> assumption

#print axioms recovered_0
alias «endpointOrder_of_mem_convex_not_mem_interior» := recovered_0

private lemma recovered_1
    {f : ℝ → EReal} (h_closed : LowerSemicontinuous f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) {a : ℝ}
    (ha : a ∈ effective_domain f) :
    LowerSemicontinuousWithinAt (fun x ↦ (f x).toReal) (effective_domain f) a := by
  first
  | exact _root_.lowerSemicontinuousWithinAt_toReal_effectiveDomain
  | exact _root_.lowerSemicontinuousWithinAt_toReal_effectiveDomain (f := f) (h_closed := h_closed) (h_ne_bot := h_ne_bot) (a := a) (ha := ha)
  | solve | apply _root_.lowerSemicontinuousWithinAt_toReal_effectiveDomain <;> assumption
  | solve | symm; apply _root_.lowerSemicontinuousWithinAt_toReal_effectiveDomain <;> assumption

#print axioms recovered_1
alias «lowerSemicontinuousWithinAt_toReal_effectiveDomain» := recovered_1

private lemma recovered_2
    {f : ℝ → EReal} (h_closed : LowerSemicontinuous f) (h_convex : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) {a : ℝ} (ha : a ∈ effective_domain f)
    (hleft : ∀ y ∈ effective_domain f, a ≤ y) :
    ContinuousWithinAt (fun x ↦ (f x).toReal) (effective_domain f) a := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Continuous.0.continuousWithinAt_toReal_of_leftEndpoint")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Continuous.0.continuousWithinAt_toReal_of_leftEndpoint") (f := f) (h_closed := h_closed) (h_convex := h_convex) (h_ne_bot := h_ne_bot) (a := a) (ha := ha) (hleft := hleft)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Continuous.0.continuousWithinAt_toReal_of_leftEndpoint") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Continuous.0.continuousWithinAt_toReal_of_leftEndpoint") <;> assumption

#print axioms recovered_2
alias «continuousWithinAt_toReal_of_leftEndpoint» := recovered_2

private lemma recovered_3
    {f : ℝ → EReal} (h_closed : LowerSemicontinuous f) (h_convex : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) {a : ℝ} (ha : a ∈ effective_domain f)
    (hright : ∀ y ∈ effective_domain f, y ≤ a) :
    ContinuousWithinAt (fun x ↦ (f x).toReal) (effective_domain f) a := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Continuous.0.continuousWithinAt_toReal_of_rightEndpoint")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Continuous.0.continuousWithinAt_toReal_of_rightEndpoint") (f := f) (h_closed := h_closed) (h_convex := h_convex) (h_ne_bot := h_ne_bot) (a := a) (ha := ha) (hright := hright)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Continuous.0.continuousWithinAt_toReal_of_rightEndpoint") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Continuous.0.continuousWithinAt_toReal_of_rightEndpoint") <;> assumption

#print axioms recovered_3
alias «continuousWithinAt_toReal_of_rightEndpoint» := recovered_3

private theorem recovered_4
    {f : ℝ → EReal} (h_closed : LowerSemicontinuous f) (h_convex : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) :
    ContinuousOn (fun x ↦ (f x).toReal) (effective_domain f) := by
  let s : Set ℝ := effective_domain f
  let g : ℝ → ℝ := fun x ↦ (f x).toReal
  have hs_convex : Convex ℝ s := effective_domain_convex_of_is_convex_function h_convex
  have hg_convex : ConvexOn ℝ s g := convexOn_toReal_of_is_convex_function h_convex h_ne_bot
  intro x hx
  by_cases hx_int : x ∈ interior s
  ·                                                                                                 
    have hcont_int : ContinuousWithinAt g (interior s) x := hg_convex.continuousOn_interior x hx_int
    have hcont_at : ContinuousAt g x :=
      (continuousWithinAt_iff_continuousAt (isOpen_interior.mem_nhds hx_int)).1 hcont_int
    exact hcont_at.continuousWithinAt
  ·                                                                               
    rcases endpointOrder_of_mem_convex_not_mem_interior hs_convex hx hx_int with hleft | hright
    · exact continuousWithinAt_toReal_of_leftEndpoint h_closed h_convex h_ne_bot hx hleft
    · exact continuousWithinAt_toReal_of_rightEndpoint h_closed h_convex h_ne_bot hx hright
#print axioms recovered_4
alias «continuousOnToRealEffectiveDomainCore» := recovered_4

theorem recovered_5
    {f : ℝ → EReal} (hproper : IsProperExtendedRealFunction f) (h_closed : LowerSemicontinuous f)
    (h_convex : is_convex_function f) :
    ContinuousOn f (effective_domain f) := by
  first
  | exact _root_.continuousOn_effective_domain_of_lowerSemicontinuous_convex_univariate
  | exact _root_.continuousOn_effective_domain_of_lowerSemicontinuous_convex_univariate (f := f) (hproper := hproper) (h_closed := h_closed) (h_convex := h_convex)
  | solve | apply _root_.continuousOn_effective_domain_of_lowerSemicontinuous_convex_univariate <;> assumption
  | solve | symm; apply _root_.continuousOn_effective_domain_of_lowerSemicontinuous_convex_univariate <;> assumption

#print axioms recovered_5
alias «continuousOn_effective_domain_of_lowerSemicontinuous_convex_univariate» := recovered_5

theorem recovered_6
    {f : ℝ → EReal} (h_closed : LowerSemicontinuous f) (h_convex : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) :
    ContinuousOn (fun x ↦ (f x).toReal) (effective_domain f) := by
  first
  | exact _root_.continuousOn_toReal_effective_domain_of_lowerSemicontinuous_convex_univariate
  | exact _root_.continuousOn_toReal_effective_domain_of_lowerSemicontinuous_convex_univariate (f := f) (h_closed := h_closed) (h_convex := h_convex) (h_ne_bot := h_ne_bot)
  | solve | apply _root_.continuousOn_toReal_effective_domain_of_lowerSemicontinuous_convex_univariate <;> assumption
  | solve | symm; apply _root_.continuousOn_toReal_effective_domain_of_lowerSemicontinuous_convex_univariate <;> assumption

#print axioms recovered_6
alias «continuousOn_toReal_effective_domain_of_lowerSemicontinuous_convex_univariate» := recovered_6

theorem recovered_7
    {f : ℝ → EReal} [IsProperExtendedRealFunction f] (h_closed : LowerSemicontinuous f)
    (h_convex : is_convex_function f) :
    ContinuousOn (fun x ↦ (f x).toReal) (effective_domain f) := by
  first
  | exact _root_.continuousOn_toReal_effective_domain_of_lowerSemicontinuous_convex_univariate_of_proper
  | exact _root_.continuousOn_toReal_effective_domain_of_lowerSemicontinuous_convex_univariate_of_proper (f := f) (h_closed := h_closed) (h_convex := h_convex)
  | solve | apply _root_.continuousOn_toReal_effective_domain_of_lowerSemicontinuous_convex_univariate_of_proper <;> assumption
  | solve | symm; apply _root_.continuousOn_toReal_effective_domain_of_lowerSemicontinuous_convex_univariate_of_proper <;> assumption

#print axioms recovered_7
alias «continuousOn_toReal_effective_domain_of_lowerSemicontinuous_convex_univariate_of_proper» := recovered_7



end Recovery_F_3339ccd2fc1ae59be8f68e82
