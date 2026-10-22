import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26
import FirstOrderMethodsOptimization_Beck_2017.Chap02.FunctionToEReal
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_4
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_7_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_30
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_4
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_22
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_12
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_15
import FirstOrderMethodsOptimization_Beck_2017.Chap05.ConjugateFunctionStrongDual
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_1
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_20
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_7
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_24
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_4
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas
import ReasLib.Analysis.Convex.Conjugate.Smooth
import ReasLib.Analysis.Convex.FunctionScaling
import ReasLib.Analysis.Convex.StrongConvexity
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9295784ebfc7b4e93fef1529

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




















universe u

noncomputable section

open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
                                                                                                
                                                  

private lemma recovered_0
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ) :
    is_convex_function f := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26.0.isConvexFunction_of_isStronglyConvex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26.0.isConvexFunction_of_isStronglyConvex") (f := f) (σ := σ) (hf := hf)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26.0.isConvexFunction_of_isStronglyConvex") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26.0.isConvexFunction_of_isStronglyConvex") <;> assumption

#print axioms recovered_0
alias «isConvexFunction_of_isStronglyConvex» := recovered_0
omit [FiniteDimensional ℝ E] in
                                                                                              
                                                                           

private lemma recovered_1
    {f : E → EReal} {σ : ℝ} (hσ : 0 < σ) (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun z ↦ (f z).toReal)) :
    ∀ x : E, ∀ g ∈ ∂ f(x), ∀ y ∈ effective_domain f,
      f y ≥ f x + ((g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  first
  | exact _root_.strongConvexSubgradientLowerBound
  | exact _root_.strongConvexSubgradientLowerBound (f := f) (σ := σ) (hσ := hσ) (h_ne_bot := h_ne_bot) (hstrong := hstrong)
  | solve | apply _root_.strongConvexSubgradientLowerBound <;> assumption
  | solve | symm; apply _root_.strongConvexSubgradientLowerBound <;> assumption

#print axioms recovered_1
alias «strongConvexSubgradientLowerBound» := recovered_1

  private lemma recovered_2
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    (x0 : E) (hx0 : x0 ∈ effective_domain f) {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x0)) :
    ∀ a : ℝ, Bornology.IsBounded {x | f x ≤ (a : EReal)} := by
  first
  | exact _root_.boundedRealSublevelSets_of_stronglyConvexSubgradient
  | exact _root_.boundedRealSublevelSets_of_stronglyConvexSubgradient (f := f) (σ := σ) (hf := hf) (x0 := x0) (hx0 := hx0) (g := g) (hg := hg)
  | solve | apply _root_.boundedRealSublevelSets_of_stronglyConvexSubgradient <;> assumption
  | solve | symm; apply _root_.boundedRealSublevelSets_of_stronglyConvexSubgradient <;> assumption

#print axioms recovered_2
alias «boundedRealSublevelSets_of_stronglyConvexSubgradient» := recovered_2
omit [FiniteDimensional ℝ E] in
                                                                                                 
                                                                                        

lemma recovered_3
    {f : E → ℝ} (hf_convex : ConvexOn ℝ Set.univ f) {x : E}
    (hdiff : DifferentiableAt ℝ f x) :
    fderiv ℝ f x ∈ subdifferentialAt f x := by
  first
  | exact _root_.fderiv_mem_subdifferentialAt_of_convexOn_univ
  | exact _root_.fderiv_mem_subdifferentialAt_of_convexOn_univ (f := f) (hf_convex := hf_convex) (x := x) (hdiff := hdiff)
  | solve | apply _root_.fderiv_mem_subdifferentialAt_of_convexOn_univ <;> assumption
  | solve | symm; apply _root_.fderiv_mem_subdifferentialAt_of_convexOn_univ <;> assumption

#print axioms recovered_3
alias «fderiv_mem_subdifferentialAt_of_convexOn_univ» := recovered_3

private lemma recovered_4
    (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal)) :
    ∀ y : StrongDual ℝ E, ∃! x : E, IsMaxOn (fun z ↦ (y z : EReal) - f z) Set.univ x := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.existsUniqueIsMaxOn_affineMinus_of_proper_closed_strongConvexOn")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.existsUniqueIsMaxOn_affineMinus_of_proper_closed_strongConvexOn") (σ := σ) (hσ := hσ) (f := f) (hf_proper := hf_proper) (hclosed := hclosed) (hstrong := hstrong)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.existsUniqueIsMaxOn_affineMinus_of_proper_closed_strongConvexOn") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.existsUniqueIsMaxOn_affineMinus_of_proper_closed_strongConvexOn") <;> assumption

#print axioms recovered_4
alias «existsUniqueIsMaxOn_affineMinus_of_proper_closed_strongConvexOn» := recovered_4

private noncomputable def recovered_5
    (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal)) :
    StrongDual ℝ E → E :=
  fun y ↦ Classical.choose <|
    existsUniqueIsMaxOn_affineMinus_of_proper_closed_strongConvexOn
      σ hσ f hf_proper hclosed hstrong y

                                                                                               
           

example : @recovered_5 = (by first | exact @(recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.affineMinusMaximizer") | (apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.affineMinusMaximizer") <;> assumption) | (intros; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.affineMinusMaximizer") <;> assumption)) := rfl
#print axioms recovered_5
private noncomputable abbrev affineMinusMaximizer
    (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal)) :
    StrongDual ℝ E → E :=
  fun y ↦ Classical.choose <|
    existsUniqueIsMaxOn_affineMinus_of_proper_closed_strongConvexOn
      σ hσ f hf_proper hclosed hstrong y

                                                                                               
           

private lemma recovered_6
    (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    (y : StrongDual ℝ E) :
    IsMaxOn (fun z ↦ (y z : EReal) - f z) Set.univ
      (affineMinusMaximizer σ hσ f hf_proper hclosed hstrong y) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.affineMinusMaximizer_isMaxOn")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.affineMinusMaximizer_isMaxOn") (σ := σ) (hσ := hσ) (f := f) (hf_proper := hf_proper) (hclosed := hclosed) (hstrong := hstrong) (y := y)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.affineMinusMaximizer_isMaxOn") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.affineMinusMaximizer_isMaxOn") <;> assumption

#print axioms recovered_6
alias «affineMinusMaximizer_isMaxOn» := recovered_6

private lemma recovered_7
    (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    {y : StrongDual ℝ E} {x : E}
    (hx : IsMaxOn (fun z ↦ (y z : EReal) - f z) Set.univ x) :
    x = affineMinusMaximizer σ hσ f hf_proper hclosed hstrong y := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.eq_affineMinusMaximizer_of_isMaxOn")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.eq_affineMinusMaximizer_of_isMaxOn") (σ := σ) (hσ := hσ) (f := f) (hf_proper := hf_proper) (hclosed := hclosed) (hstrong := hstrong) (y := y) (x := x) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.eq_affineMinusMaximizer_of_isMaxOn") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.eq_affineMinusMaximizer_of_isMaxOn") <;> assumption

#print axioms recovered_7
alias «eq_affineMinusMaximizer_of_isMaxOn» := recovered_7

private lemma recovered_8
    (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    (y : StrongDual ℝ E) :
    ((y : StrongDual ℝ E) : Module.Dual ℝ E) ∈
      ∂ f(affineMinusMaximizer σ hσ f hf_proper hclosed hstrong y) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.affineMinusMaximizer_mem_subdifferential")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.affineMinusMaximizer_mem_subdifferential") (σ := σ) (hσ := hσ) (f := f) (hf_proper := hf_proper) (hclosed := hclosed) (hstrong := hstrong) (y := y)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.affineMinusMaximizer_mem_subdifferential") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.affineMinusMaximizer_mem_subdifferential") <;> assumption

#print axioms recovered_8
alias «affineMinusMaximizer_mem_subdifferential» := recovered_8

private lemma recovered_9
    (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal)) :
    ∀ y₁ y₂ : StrongDual ℝ E,
      ‖affineMinusMaximizer σ hσ f hf_proper hclosed hstrong y₁ -
          affineMinusMaximizer σ hσ f hf_proper hclosed hstrong y₂‖ ≤
        (1 / σ) * ‖y₁ - y₂‖ := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.affineMinusMaximizer_lipschitz")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.affineMinusMaximizer_lipschitz") (σ := σ) (hσ := hσ) (f := f) (hf_proper := hf_proper) (hclosed := hclosed) (hstrong := hstrong)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.affineMinusMaximizer_lipschitz") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.affineMinusMaximizer_lipschitz") <;> assumption

#print axioms recovered_9
alias «affineMinusMaximizer_lipschitz» := recovered_9

private lemma recovered_10
    {a b A B : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hab : a + b = 1) :
    a * A ^ (2 : ℕ) + b * B ^ (2 : ℕ) ≥ a * b * (A + B) ^ (2 : ℕ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26.0.weightedSqNorm_lowerBound")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26.0.weightedSqNorm_lowerBound") (a := a) (b := b) (A := A) (B := B) (_ha := _ha) (_hb := _hb) (hab := hab)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26.0.weightedSqNorm_lowerBound") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26.0.weightedSqNorm_lowerBound") <;> assumption

#print axioms recovered_10
alias «weightedSqNorm_lowerBound» := recovered_10

private lemma recovered_11
    (σ : ℝ) (hσ : 0 < σ) {f : E → ℝ}
    (hf_smooth : is_l_smooth_on f Set.univ (Real.toNNReal (1 / σ)))
    (x : E) (y : StrongDual ℝ E) :
    conjugate_function_strongDual f.toEReal y ≥
      (y x : EReal) - f x +
        ((((σ / 2) * ‖y - fderiv ℝ f x‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26.0.conjugateStrongDual_lowerBound_of_smoothBasepoint")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26.0.conjugateStrongDual_lowerBound_of_smoothBasepoint") (σ := σ) (hσ := hσ) (f := f) (hf_smooth := hf_smooth) (x := x) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26.0.conjugateStrongDual_lowerBound_of_smoothBasepoint") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26.0.conjugateStrongDual_lowerBound_of_smoothBasepoint") <;> assumption

#print axioms recovered_11
alias «conjugateStrongDual_lowerBound_of_smoothBasepoint» := recovered_11
omit [FiniteDimensional ℝ E] in
                                                                                       
                                                    

private lemma recovered_12
    {f : E → ℝ} {y : StrongDual ℝ E} {ε : ℝ}
    (hy : y ∈ effective_domain (conjugate_function_strongDual f.toEReal))
    (hε : 0 < ε) :
    ∃ x : E,
      conjugate_function_strongDual f.toEReal y - (ε : EReal) <
        (y x : EReal) - f x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26.0.approxFenchelWitness_of_memEffectiveDomain_conjugateStrongDual")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26.0.approxFenchelWitness_of_memEffectiveDomain_conjugateStrongDual") (f := f) (y := y) (ε := ε) (hy := hy) (hε := hε)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26.0.approxFenchelWitness_of_memEffectiveDomain_conjugateStrongDual") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26.0.approxFenchelWitness_of_memEffectiveDomain_conjugateStrongDual") <;> assumption

#print axioms recovered_12
alias «approxFenchelWitness_of_memEffectiveDomain_conjugateStrongDual» := recovered_12

theorem recovered_13
    (σ : ℝ) (hσ : 0 < σ) (f : E → ℝ) (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_smooth : is_l_smooth_on f Set.univ (Real.toNNReal (1 / σ))) :
    StrongConvexOn
      (effective_domain (conjugate_function_strongDual f.toEReal))
      σ
      (fun y : StrongDual ℝ E ↦ (conjugate_function_strongDual f.toEReal y).toReal) := by
  first
  | exact _root_.strongConvexOn_toReal_conjugate_function_of_convex_is_l_smooth
  | exact _root_.strongConvexOn_toReal_conjugate_function_of_convex_is_l_smooth (σ := σ) (hσ := hσ) (f := f) (hf_convex := hf_convex) (hf_smooth := hf_smooth)
  | solve | apply _root_.strongConvexOn_toReal_conjugate_function_of_convex_is_l_smooth <;> assumption
  | solve | symm; apply _root_.strongConvexOn_toReal_conjugate_function_of_convex_is_l_smooth <;> assumption

#print axioms recovered_13
alias «strongConvexOn_toReal_conjugate_function_of_convex_is_l_smooth» := recovered_13

theorem recovered_14
    (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal)) :
    ∀ y : StrongDual ℝ E,
      conjugate_function_strongDual f y ≠ ⊥ ∧ conjugate_function_strongDual f y < ⊤ := by
  first
  | exact _root_.conjugate_function_finite_of_proper_closed_strongConvexOn
  | exact _root_.conjugate_function_finite_of_proper_closed_strongConvexOn (σ := σ) (hσ := hσ) (f := f) (hf_proper := hf_proper) (hclosed := hclosed) (hstrong := hstrong)
  | solve | apply _root_.conjugate_function_finite_of_proper_closed_strongConvexOn <;> assumption
  | solve | symm; apply _root_.conjugate_function_finite_of_proper_closed_strongConvexOn <;> assumption

#print axioms recovered_14
alias «conjugate_function_finite_of_proper_closed_strongConvexOn» := recovered_14

private lemma recovered_15
    (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    (y : StrongDual ℝ E) :
    HasFDerivAt
      (fun z : StrongDual ℝ E ↦ (conjugate_function_strongDual f z).toReal)
      (NormedSpace.inclusionInDoubleDual ℝ E
        (affineMinusMaximizer σ hσ f hf_proper hclosed hstrong y))
      y := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.hasFDerivAt_toRealConjugate_of_affineMinusMaximizer")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.hasFDerivAt_toRealConjugate_of_affineMinusMaximizer") (σ := σ) (hσ := hσ) (f := f) (hf_proper := hf_proper) (hclosed := hclosed) (hstrong := hstrong) (y := y)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.hasFDerivAt_toRealConjugate_of_affineMinusMaximizer") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Conjugate.Smooth.0.conjugate_function_strongDual.hasFDerivAt_toRealConjugate_of_affineMinusMaximizer") <;> assumption

#print axioms recovered_15
alias «hasFDerivAt_toRealConjugate_of_affineMinusMaximizer» := recovered_15

theorem recovered_16
    (σ : ℝ) (hσ : 0 < σ) (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal)) :
    is_l_smooth_on
      (fun y : StrongDual ℝ E ↦ (conjugate_function_strongDual f y).toReal)
      Set.univ
      (Real.toNNReal (1 / σ)) := by
  first
  | exact _root_.conjugate_function_strongDual.isLSmoothOn_of_strongConvexOn
  | exact _root_.conjugate_function_strongDual.isLSmoothOn_of_strongConvexOn (σ := σ) (hσ := hσ) (f := f) (hf_proper := hf_proper) (hclosed := hclosed) (hstrong := hstrong)
  | solve | apply _root_.conjugate_function_strongDual.isLSmoothOn_of_strongConvexOn <;> assumption
  | solve | symm; apply _root_.conjugate_function_strongDual.isLSmoothOn_of_strongConvexOn <;> assumption

#print axioms recovered_16
alias «is_l_smooth_on_toReal_conjugate_function_strongDual_of_proper_closed_strongConvexOn» := recovered_16
end


end


end Recovery_F_9295784ebfc7b4e93fef1529
