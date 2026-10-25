import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_3
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_15
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_1
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_1_1
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_2
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_4
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Lemma_12_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3e6737aa19934fed7c00d9ba

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name












universe u v

noncomputable section

open Set
open InnerProductSpace (toDual toDualMap)

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

                                                                                               
                     

private theorem recovered_0
    {S : Set E} {T : Set V} {x : E} {z : V}
    (hx : x ∈ intrinsicInterior ℝ S)
    (hz : z ∈ intrinsicInterior ℝ T) :
    (x, z) ∈ intrinsicInterior ℝ (S ×ˢ T) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.memIntrinsicInterior_prod")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.memIntrinsicInterior_prod") (S := S) (T := T) (x := x) (z := z) (hx := hx) (hz := hz)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.memIntrinsicInterior_prod") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.memIntrinsicInterior_prod") <;> assumption

#print axioms recovered_0
alias «memIntrinsicInterior_prod» := recovered_0

private theorem recovered_1
    {W : Type*} {P : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MetricSpace P] [NormedAddTorsor W P]
    (s : AffineSubspace ℝ P) {x : P} (hx : x ∈ (s : Set P)) :
    x ∈ intrinsicInterior ℝ (s : Set P) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.memIntrinsicInterior_affineSubspace")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.memIntrinsicInterior_affineSubspace") (W := W) (P := P) (s := s) (x := x) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.memIntrinsicInterior_affineSubspace") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.memIntrinsicInterior_affineSubspace") <;> assumption

#print axioms recovered_1
alias «memIntrinsicInterior_affineSubspace» := recovered_1

private theorem recovered_2
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (xz : E × V) :
    composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd) xz ≠ ⊥ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitObjective_ne_bot")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitObjective_ne_bot") (f := f) (g := g) (A := A) (σ := σ) (h_problem := h_problem) (xz := xz)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitObjective_ne_bot") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitObjective_ne_bot") <;> assumption

#print axioms recovered_2
alias «splitObjective_ne_bot» := recovered_2

private theorem recovered_3
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    effective_domain (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd)) =
      effective_domain f ×ˢ effective_domain g := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.effectiveDomain_splitObjective")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.effectiveDomain_splitObjective") (f := f) (g := g) (A := A) (σ := σ) (h_problem := h_problem)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.effectiveDomain_splitObjective") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.effectiveDomain_splitObjective") <;> assumption

#print axioms recovered_3
alias «effectiveDomain_splitObjective» := recovered_3

private theorem recovered_4
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    is_convex_function (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitObjective_convex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitObjective_convex") (f := f) (g := g) (A := A) (σ := σ) (h_problem := h_problem)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitObjective_convex") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitObjective_convex") <;> assumption

#print axioms recovered_4
alias «splitObjective_convex» := recovered_4

private theorem recovered_5
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    IsProperExtendedRealFunction (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitObjective_proper")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitObjective_proper") (f := f) (g := g) (A := A) (σ := σ) (h_problem := h_problem)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitObjective_proper") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitObjective_proper") <;> assumption

#print axioms recovered_5
alias «splitObjective_proper» := recovered_5

private theorem recovered_6
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) :
    dual_based_proximal_gradient_primal_optimal_value f g A =
      sInf
        (Set.range
            (constrained_problem_objective
              (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))
              (Set.univ.graphOn A))) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitConstrainedPrimalValue_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitConstrainedPrimalValue_eq") (f := f) (g := g) (A := A)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitConstrainedPrimalValue_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitConstrainedPrimalValue_eq") <;> assumption

#print axioms recovered_6
alias «splitConstrainedPrimalValue_eq» := recovered_6

private theorem recovered_7
    (A : E →ₗ[ℝ] V) :
    Convex ℝ (Set.univ.graphOn A) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphOn_convex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphOn_convex") (A := A)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphOn_convex") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphOn_convex") <;> assumption

#print axioms recovered_7
alias «graphOn_convex» := recovered_7

private theorem recovered_8
    (A : E →ₗ[ℝ] V) :
    IsProperExtendedRealFunction (extendedIndicator (Set.univ.graphOn A)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphIndicator_proper")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphIndicator_proper") (A := A)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphIndicator_proper") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphIndicator_proper") <;> assumption

#print axioms recovered_8
alias «graphIndicator_proper» := recovered_8

private theorem recovered_9
    (A : E →ₗ[ℝ] V) :
    is_convex_function (extendedIndicator (Set.univ.graphOn A)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphIndicator_convex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphIndicator_convex") (A := A)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphIndicator_convex") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphIndicator_convex") <;> assumption

#print axioms recovered_9
alias «graphIndicator_convex» := recovered_9

private theorem recovered_10
    (A : E →ₗ[ℝ] V) :
    IsCone (Set.univ.graphOn A) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphOn_isCone")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphOn_isCone") (A := A)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphOn_isCone") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphOn_isCone") <;> assumption

#print axioms recovered_10
alias «graphOn_isCone» := recovered_10

private theorem recovered_11
    (A : E →ₗ[ℝ] V) :
    Set.univ.graphOn A = (LinearMap.graph A : Set (E × V)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphOn_eq_linearMap_graph")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphOn_eq_linearMap_graph") (A := A)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphOn_eq_linearMap_graph") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphOn_eq_linearMap_graph") <;> assumption

#print axioms recovered_11
alias «graphOn_eq_linearMap_graph» := recovered_11

private theorem recovered_12
    (A : E →ₗ[ℝ] V) :
    (0 : E × V) ∈ Set.univ.graphOn A :=  by
  simp [Set.mem_graphOn]

/-  Helper for Theorem 12.2: every graph-feasible pair lies in the intrinsic interior of the
graph constraint set. -/

#print axioms recovered_12
alias «zero_mem_graphOn» := recovered_12

private theorem recovered_13
    (A : E →ₗ[ℝ] V) {xz : E × V} (hxz : xz ∈ Set.univ.graphOn A) :
    xz ∈ intrinsicInterior ℝ (Set.univ.graphOn A) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.memIntrinsicInterior_graphOn")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.memIntrinsicInterior_graphOn") (A := A) (xz := xz) (hxz := hxz)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.memIntrinsicInterior_graphOn") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.memIntrinsicInterior_graphOn") <;> assumption

#print axioms recovered_13
alias «memIntrinsicInterior_graphOn» := recovered_13

private theorem recovered_14
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    ∃ xHat zHat,
      xHat ∈ intrinsicInterior ℝ (effective_domain f) ∧
        zHat ∈ intrinsicInterior ℝ (effective_domain g) ∧
          (xHat, zHat) ∈ Set.univ.graphOn A := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphQualificationWitness")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphQualificationWitness") (f := f) (g := g) (A := A) (σ := σ) (h_problem := h_problem)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphQualificationWitness") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphQualificationWitness") <;> assumption

#print axioms recovered_14
alias «splitGraphQualificationWitness» := recovered_14

private theorem recovered_15
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    (intrinsicInterior ℝ
        (effective_domain (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))) ∩
      intrinsicInterior ℝ
        (effective_domain (extendedIndicator (Set.univ.graphOn A)))).Nonempty := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphFenchelQualification_nonempty")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphFenchelQualification_nonempty") (f := f) (g := g) (A := A) (σ := σ) (h_problem := h_problem)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphFenchelQualification_nonempty") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphFenchelQualification_nonempty") <;> assumption

#print axioms recovered_15
alias «splitGraphFenchelQualification_nonempty» := recovered_15

private noncomputable def recovered_16
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (f g : W → EReal) : W → EReal :=
  fun d ↦ sInf (Set.range fun u : W ↦ f u + g (u + d))

                                                                                                 
                                         

example : @recovered_16 = (by first | exact @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.localZeroCaseValue") | (apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.localZeroCaseValue") <;> assumption) | (intros; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.localZeroCaseValue") <;> assumption)) := rfl
#print axioms recovered_16
private noncomputable abbrev localZeroCaseValue
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (f g : W → EReal) : W → EReal :=
  fun d ↦ sInf (Set.range fun u : W ↦ f u + g (u + d))

                                                                                                 
                                         

private theorem recovered_17
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (f g : W → EReal)
    {u d : W} (hu₁ : u ∈ effective_domain f) (hu₂ : u + d ∈ effective_domain g) :
    d ∈ effective_domain (localZeroCaseValue f g) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.mem_effectiveDomain_localZeroCaseValue_of_mem_domains")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.mem_effectiveDomain_localZeroCaseValue_of_mem_domains") (W := W) (f := f) (g := g) (u := u) (d := d) (hu₁ := hu₁) (hu₂ := hu₂)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.mem_effectiveDomain_localZeroCaseValue_of_mem_domains") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.mem_effectiveDomain_localZeroCaseValue_of_mem_domains") <;> assumption

#print axioms recovered_17
alias «mem_effectiveDomain_localZeroCaseValue_of_mem_domains» := recovered_17

private theorem recovered_18
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (f g : W → EReal) (hf_ne_bot : ∀ x : W, f x ≠ ⊥) (hg_ne_bot : ∀ x : W, g x ≠ ⊥)
    {d : W} :
    d ∈ effective_domain (localZeroCaseValue f g) ↔
      ∃ u : W, u ∈ effective_domain f ∧ u + d ∈ effective_domain g := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.mem_effectiveDomain_localZeroCaseValue_iff_exists")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.mem_effectiveDomain_localZeroCaseValue_iff_exists") (W := W) (f := f) (g := g) (hf_ne_bot := hf_ne_bot) (hg_ne_bot := hg_ne_bot) (d := d)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.mem_effectiveDomain_localZeroCaseValue_iff_exists") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.mem_effectiveDomain_localZeroCaseValue_iff_exists") <;> assumption

#print axioms recovered_18
alias «mem_effectiveDomain_localZeroCaseValue_iff_exists» := recovered_18

private theorem recovered_19
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (f g : W → EReal) (hf_ne_bot : ∀ x : W, f x ≠ ⊥) (hg_ne_bot : ∀ x : W, g x ≠ ⊥)
    (hf_convex : is_convex_function f) (hg_convex : is_convex_function g) :
    is_convex_function (localZeroCaseValue f g) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.localZeroCaseValue_isConvex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.localZeroCaseValue_isConvex") (W := W) (f := f) (g := g) (hf_ne_bot := hf_ne_bot) (hg_ne_bot := hg_ne_bot) (hf_convex := hf_convex) (hg_convex := hg_convex)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.localZeroCaseValue_isConvex") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.localZeroCaseValue_isConvex") <;> assumption

#print axioms recovered_19
alias «localZeroCaseValue_isConvex» := recovered_19

private theorem recovered_20
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (f g : W → EReal) :
    localZeroCaseValue f g (0 : W) = sInf (Set.range fun x : W ↦ f x + g x) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.localZeroCaseValue_zero_eq_primalValue")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.localZeroCaseValue_zero_eq_primalValue") (W := W) (f := f) (g := g)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.localZeroCaseValue_zero_eq_primalValue") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.localZeroCaseValue_zero_eq_primalValue") <;> assumption

#print axioms recovered_20
alias «localZeroCaseValue_zero_eq_primalValue» := recovered_20

private theorem recovered_21
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (f g : W → EReal)
    (hf_ne_bot : ∀ x : W, f x ≠ ⊥) (hg_ne_bot : ∀ x : W, g x ≠ ⊥)
    (hqual :
      (intrinsicInterior ℝ (effective_domain f) ∩
        intrinsicInterior ℝ (effective_domain g)).Nonempty) :
    (0 : W) ∈ intrinsicInterior ℝ (effective_domain (localZeroCaseValue f g)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.zero_mem_intrinsicInterior_effectiveDomain_localZeroCaseValue")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.zero_mem_intrinsicInterior_effectiveDomain_localZeroCaseValue") (W := W) (f := f) (g := g) (hf_ne_bot := hf_ne_bot) (hg_ne_bot := hg_ne_bot) (hqual := hqual)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.zero_mem_intrinsicInterior_effectiveDomain_localZeroCaseValue") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.zero_mem_intrinsicInterior_effectiveDomain_localZeroCaseValue") <;> assumption

#print axioms recovered_21
alias «zero_mem_intrinsicInterior_effectiveDomain_localZeroCaseValue» := recovered_21

private theorem recovered_22
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (f g : W → EReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : IsProperExtendedRealFunction g) :
    fenchel_dual_problem_value f g ≤ localZeroCaseValue f g (0 : W) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.fenchelDualProblemValue_le_localZeroCaseValue_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.fenchelDualProblemValue_le_localZeroCaseValue_zero") (W := W) (f := f) (g := g) (hf_proper := hf_proper) (hg_proper := hg_proper)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.fenchelDualProblemValue_le_localZeroCaseValue_zero") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.fenchelDualProblemValue_le_localZeroCaseValue_zero") <;> assumption

#print axioms recovered_22
alias «fenchelDualProblemValue_le_localZeroCaseValue_zero» := recovered_22

private theorem recovered_23
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (f g : W → EReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : IsProperExtendedRealFunction g)
    {η : Module.Dual ℝ W}
    (hη : η ∈ subdifferential (localZeroCaseValue f g) (0 : W)) :
    localZeroCaseValue f g (0 : W) ≤ fenchel_dual_objective f g (-η) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.localZeroCaseValue_le_fenchelDualObjective_of_mem_subdifferential_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.localZeroCaseValue_le_fenchelDualObjective_of_mem_subdifferential_zero") (W := W) (f := f) (g := g) (hf_proper := hf_proper) (hg_proper := hg_proper) (η := η) (hη := hη)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.localZeroCaseValue_le_fenchelDualObjective_of_mem_subdifferential_zero") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.localZeroCaseValue_le_fenchelDualObjective_of_mem_subdifferential_zero") <;> assumption

#print axioms recovered_23
alias «localZeroCaseValue_le_fenchelDualObjective_of_mem_subdifferential_zero» := recovered_23

private noncomputable def recovered_24
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) : E × V → EReal :=
  localZeroCaseValue
    (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))
    (extendedIndicator (Set.univ.graphOn A))

                                                                                           
                          

example : @recovered_24 = (by first | exact @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitZeroCaseValue") | (apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitZeroCaseValue") <;> assumption) | (intros; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitZeroCaseValue") <;> assumption)) := rfl
#print axioms recovered_24
private noncomputable abbrev splitZeroCaseValue
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) : E × V → EReal :=
  localZeroCaseValue
    (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))
    (extendedIndicator (Set.univ.graphOn A))

                                                                                           
                          

private theorem recovered_25
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) :
    splitZeroCaseValue f g A (0 : E × V) =
      sInf (Set.range
        (composite_model_objective
          (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))
          (extendedIndicator (Set.univ.graphOn A)))) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitZeroCaseValue_zero_eqSplitFenchelPrimalInfimum")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitZeroCaseValue_zero_eqSplitFenchelPrimalInfimum") (f := f) (g := g) (A := A)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitZeroCaseValue_zero_eqSplitFenchelPrimalInfimum") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitZeroCaseValue_zero_eqSplitFenchelPrimalInfimum") <;> assumption

#print axioms recovered_25
alias «splitZeroCaseValue_zero_eqSplitFenchelPrimalInfimum» := recovered_25

private theorem recovered_26
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    (0 : E × V) ∈ intrinsicInterior ℝ (effective_domain (splitZeroCaseValue f g A)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitZeroCaseOrigin_memIntrinsicInterior")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitZeroCaseOrigin_memIntrinsicInterior") (f := f) (g := g) (A := A) (σ := σ) (h_problem := h_problem)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitZeroCaseOrigin_memIntrinsicInterior") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitZeroCaseOrigin_memIntrinsicInterior") <;> assumption

#print axioms recovered_26
alias «splitZeroCaseOrigin_memIntrinsicInterior» := recovered_26

private theorem recovered_27
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    sInf (Set.range
      (composite_model_objective
        (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))
        (extendedIndicator (Set.univ.graphOn A)))) =
      fenchel_dual_problem_value
        (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))
        (extendedIndicator (Set.univ.graphOn A)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitFenchelStrongDualityLocalAxiomClean")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitFenchelStrongDualityLocalAxiomClean") (f := f) (g := g) (A := A) (σ := σ) (h_problem := h_problem)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitFenchelStrongDualityLocalAxiomClean") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitFenchelStrongDualityLocalAxiomClean") <;> assumption

#print axioms recovered_27
alias «splitFenchelStrongDualityLocalAxiomClean» := recovered_27

private theorem recovered_28
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    ∃ ψ : Module.Dual ℝ (E × V),
      IsGreatest
        (Set.range
          (fenchel_dual_objective
            (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))
            (extendedIndicator (Set.univ.graphOn A))))
        (fenchel_dual_objective
          (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))
          (extendedIndicator (Set.univ.graphOn A))
          ψ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitFenchelDualAttainsLocalAxiomClean")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitFenchelDualAttainsLocalAxiomClean") (f := f) (g := g) (A := A) (σ := σ) (h_problem := h_problem)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitFenchelDualAttainsLocalAxiomClean") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitFenchelDualAttainsLocalAxiomClean") <;> assumption

#print axioms recovered_28
alias «splitFenchelDualAttainsLocalAxiomClean» := recovered_28

private theorem recovered_29
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    dual_based_proximal_gradient_primal_optimal_value f g A =
      sInf (Set.range
        (composite_model_objective
          (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))
          (extendedIndicator (Set.univ.graphOn A)))) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitPrimalValue_eqFenchelPrimalInfimum")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitPrimalValue_eqFenchelPrimalInfimum") (f := f) (g := g) (A := A) (σ := σ) (h_problem := h_problem)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitPrimalValue_eqFenchelPrimalInfimum") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitPrimalValue_eqFenchelPrimalInfimum") <;> assumption

#print axioms recovered_29
alias «splitPrimalValue_eqFenchelPrimalInfimum» := recovered_29

private def recovered_30
    (A : E →ₗ[ℝ] V) (y : Module.Dual ℝ V) :
    Module.Dual ℝ (E × V) :=
  (A.dualMap y).comp (LinearMap.fst ℝ E V) -
    y.comp (LinearMap.snd ℝ E V)

                                                                              
                        

example : @recovered_30 = (by first | exact @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphDual") | (apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphDual") <;> assumption) | (intros; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphDual") <;> assumption)) := rfl
#print axioms recovered_30
private abbrev graphDual
    (A : E →ₗ[ℝ] V) (y : Module.Dual ℝ V) :
    Module.Dual ℝ (E × V) :=
  (A.dualMap y).comp (LinearMap.fst ℝ E V) -
    y.comp (LinearMap.snd ℝ E V)

                                                                              
                        

@[simp] private theorem recovered_31
    (A : E →ₗ[ℝ] V) (y : Module.Dual ℝ V) (xz : E × V) :
    graphDual A y xz = ((A.dualMap y) xz.1 : ℝ) - y xz.2 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphDual_apply")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphDual_apply") (A := A) (y := y) (xz := xz)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphDual_apply") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphDual_apply") <;> assumption

#print axioms recovered_31
alias «graphDual_apply» := recovered_31

private theorem recovered_32
    (A : E →ₗ[ℝ] V) (y : Module.Dual ℝ V) (x : E) :
    graphDual A y (x, A x) = 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphDual_graph_eq_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphDual_graph_eq_zero") (A := A) (y := y) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphDual_graph_eq_zero") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphDual_graph_eq_zero") <;> assumption

#print axioms recovered_32
alias «graphDual_graph_eq_zero» := recovered_32

private theorem recovered_33
    (A : E →ₗ[ℝ] V) (ψ : Module.Dual ℝ (E × V)) :
    ψ ∈ polar_cone (Set.univ.graphOn A) ↔ ∃ y : Module.Dual ℝ V, ψ = graphDual A y := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.memPolarCone_graphOn_iff_exists_graphDual")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.memPolarCone_graphOn_iff_exists_graphDual") (A := A) (ψ := ψ)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.memPolarCone_graphOn_iff_exists_graphDual") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.memPolarCone_graphOn_iff_exists_graphDual") <;> assumption

#print axioms recovered_33
alias «memPolarCone_graphOn_iff_exists_graphDual» := recovered_33

private theorem recovered_34
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (h : W → EReal) (η : Module.Dual ℝ W) :
    sInf (Set.range fun x : W ↦ h x - (η x : EReal)) = -conjugate_function h η := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.ereal_sInf_range_sub_pairing_eq_neg_conjugate")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.ereal_sInf_range_sub_pairing_eq_neg_conjugate") (W := W) (h := h) (η := η)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.ereal_sInf_range_sub_pairing_eq_neg_conjugate") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.ereal_sInf_range_sub_pairing_eq_neg_conjugate") <;> assumption

#print axioms recovered_34
alias «ereal_sInf_range_sub_pairing_eq_neg_conjugate» := recovered_34

@[simp] private theorem recovered_35
    (A : E →ₗ[ℝ] V) (y : Module.Dual ℝ V) :
    graphDual A (-y) = -graphDual A y := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphDual_neg")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphDual_neg") (A := A) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphDual_neg") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphDual_neg") <;> assumption

#print axioms recovered_35
alias «graphDual_neg» := recovered_35

private theorem recovered_36
    (A : E →ₗ[ℝ] V) :
    support_function (Set.univ.graphOn A) =
      extendedIndicator (Set.range (graphDual A)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.supportFunction_graphOn_eqIndicator_graphDualRange")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.supportFunction_graphOn_eqIndicator_graphDualRange") (A := A)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.supportFunction_graphOn_eqIndicator_graphDualRange") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.supportFunction_graphOn_eqIndicator_graphDualRange") <;> assumption

#print axioms recovered_36
alias «supportFunction_graphOn_eqIndicator_graphDualRange» := recovered_36

private theorem recovered_37
    (A : E →ₗ[ℝ] V) (ψ : Module.Dual ℝ (E × V)) :
    -ψ ∈ Set.range (graphDual A) ↔ ψ ∈ Set.range (graphDual A) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.neg_mem_graphDualRange_iff")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.neg_mem_graphDualRange_iff") (A := A) (ψ := ψ)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.neg_mem_graphDualRange_iff") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.neg_mem_graphDualRange_iff") <;> assumption

#print axioms recovered_37
alias «neg_mem_graphDualRange_iff» := recovered_37

private theorem recovered_38
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (_h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (y : Module.Dual ℝ V) (xz : E × V) :
    composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd) xz -
        ((graphDual A y) xz : EReal) =
      dual_based_proximal_gradient_lagrangian f g A xz.1 xz.2 y := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitObjective_sub_graphDual_eq_lagrangian")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitObjective_sub_graphDual_eq_lagrangian") (f := f) (g := g) (A := A) (σ := σ) (_h_problem := _h_problem) (y := y) (xz := xz)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitObjective_sub_graphDual_eq_lagrangian") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitObjective_sub_graphDual_eq_lagrangian") <;> assumption

#print axioms recovered_38
alias «splitObjective_sub_graphDual_eq_lagrangian» := recovered_38

private theorem recovered_39
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (y : Module.Dual ℝ V) :
    -conjugate_function (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd)) (graphDual A y) =
      dual_based_proximal_gradient_lagrange_dual_objective f g A y := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.negConjugate_splitObjective_graphDual_eqDualObjective")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.negConjugate_splitObjective_graphDual_eqDualObjective") (f := f) (g := g) (A := A) (σ := σ) (h_problem := h_problem) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.negConjugate_splitObjective_graphDual_eqDualObjective") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.negConjugate_splitObjective_graphDual_eqDualObjective") <;> assumption

#print axioms recovered_39
alias «negConjugate_splitObjective_graphDual_eqDualObjective» := recovered_39

private theorem recovered_40
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (y : Module.Dual ℝ V) :
    fenchel_dual_objective
        (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))
        (extendedIndicator (Set.univ.graphOn A))
        (graphDual A y) =
      dual_based_proximal_gradient_lagrange_dual_objective f g A y := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphFenchelDualObjective_onGraphDual")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphFenchelDualObjective_onGraphDual") (f := f) (g := g) (A := A) (σ := σ) (h_problem := h_problem) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphFenchelDualObjective_onGraphDual") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphFenchelDualObjective_onGraphDual") <;> assumption

#print axioms recovered_40
alias «splitGraphFenchelDualObjective_onGraphDual» := recovered_40

private theorem recovered_41
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V)
    (ψ : Module.Dual ℝ (E × V))
    (hψ : ψ ∉ Set.range (graphDual A)) :
    fenchel_dual_objective
        (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))
        (extendedIndicator (Set.univ.graphOn A))
        ψ = ⊥ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphFenchelDualObjective_eqBot_of_notMemGraphDualRange")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphFenchelDualObjective_eqBot_of_notMemGraphDualRange") (f := f) (g := g) (A := A) (ψ := ψ) (hψ := hψ)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphFenchelDualObjective_eqBot_of_notMemGraphDualRange") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphFenchelDualObjective_eqBot_of_notMemGraphDualRange") <;> assumption

#print axioms recovered_41
alias «splitGraphFenchelDualObjective_eqBot_of_notMemGraphDualRange» := recovered_41

private theorem recovered_42
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    fenchel_dual_problem_value
        (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))
        (extendedIndicator (Set.univ.graphOn A)) =
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphFenchelDualProblemValue_eqLagrangeDualProblemValue")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphFenchelDualProblemValue_eqLagrangeDualProblemValue") (f := f) (g := g) (A := A) (σ := σ) (h_problem := h_problem)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphFenchelDualProblemValue_eqLagrangeDualProblemValue") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.splitGraphFenchelDualProblemValue_eqLagrangeDualProblemValue") <;> assumption

#print axioms recovered_42
alias «splitGraphFenchelDualProblemValue_eqLagrangeDualProblemValue» := recovered_42

private theorem recovered_43
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    dual_based_proximal_gradient_primal_optimal_value f g A =
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.dualBasedProximalGradientProblemStrongDualityLocal")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.dualBasedProximalGradientProblemStrongDualityLocal") (f := f) (g := g) (A := A) (σ := σ) (h_problem := h_problem)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.dualBasedProximalGradientProblemStrongDualityLocal") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.dualBasedProximalGradientProblemStrongDualityLocal") <;> assumption

#print axioms recovered_43
alias «dualBasedProximalGradientProblemStrongDualityLocal» := recovered_43

private theorem recovered_44
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) (y : V) :
    dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y =
      dual_based_proximal_gradient_lagrange_dual_objective f g A (toDualMap ℝ V y) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.primalDualObjective_eqDualOwner")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.primalDualObjective_eqDualOwner") (f := f) (g := g) (A := A) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.primalDualObjective_eqDualOwner") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.primalDualObjective_eqDualOwner") <;> assumption

#print axioms recovered_44
alias «primalDualObjective_eqDualOwner» := recovered_44

private theorem recovered_45
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) (y : V) :
    dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y ≤
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.primalDualObjective_leDualProblemValue")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.primalDualObjective_leDualProblemValue") (f := f) (g := g) (A := A) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.primalDualObjective_leDualProblemValue") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.primalDualObjective_leDualProblemValue") <;> assumption

#print axioms recovered_45
alias «primalDualObjective_leDualProblemValue» := recovered_45

private theorem recovered_46
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) (yDual : Module.Dual ℝ V) :
    let y : V := (toDual ℝ V).symm (LinearMap.toContinuousLinearMap yDual)
    dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y =
      dual_based_proximal_gradient_lagrange_dual_objective f g A yDual := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.primalDualObjective_eqDualOwner_ofDual")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.primalDualObjective_eqDualOwner_ofDual") (f := f) (g := g) (A := A) (yDual := yDual)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.primalDualObjective_eqDualOwner_ofDual") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.primalDualObjective_eqDualOwner_ofDual") <;> assumption

#print axioms recovered_46
alias «primalDualObjective_eqDualOwner_ofDual» := recovered_46

private theorem recovered_47
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    ∃ y : V,
      IsGreatest
        (Set.range (dual_based_proximal_gradient_lagrange_dual_objective_primal f g A))
        (dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphDualGreatest_toPrimalExistsIsGreatest")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphDualGreatest_toPrimalExistsIsGreatest") (f := f) (g := g) (A := A) (σ := σ) (h_problem := h_problem)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphDualGreatest_toPrimalExistsIsGreatest") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.graphDualGreatest_toPrimalExistsIsGreatest") <;> assumption

#print axioms recovered_47
alias «graphDualGreatest_toPrimalExistsIsGreatest» := recovered_47

private theorem recovered_48
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    ∃ r : ℝ, dual_based_proximal_gradient_lagrange_dual_problem_value f g A = (r : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.dualBasedDualProblemValue_finite")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.dualBasedDualProblemValue_finite") (f := f) (g := g) (A := A) (σ := σ) (h_problem := h_problem)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.dualBasedDualProblemValue_finite") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2.0.dualBasedDualProblemValue_finite") <;> assumption

#print axioms recovered_48
alias «dualBasedDualProblemValue_finite» := recovered_48

theorem recovered_49
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) (σ : PosReal)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    dual_based_proximal_gradient_primal_optimal_value f g A =
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A := by
  first
  | exact _root_.dual_based_proximal_gradient_problem_strong_duality
  | exact _root_.dual_based_proximal_gradient_problem_strong_duality (f := f) (g := g) (A := A) (σ := σ) (h_problem := h_problem)
  | solve | apply _root_.dual_based_proximal_gradient_problem_strong_duality <;> assumption
  | solve | symm; apply _root_.dual_based_proximal_gradient_problem_strong_duality <;> assumption

#print axioms recovered_49
alias «dual_based_proximal_gradient_problem_strong_duality» := recovered_49

theorem recovered_50
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) (σ : PosReal)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    ∃ y : V,
      IsGreatest
        (Set.range (dual_based_proximal_gradient_lagrange_dual_objective_primal f g A))
        (dual_based_proximal_gradient_lagrange_dual_objective_primal f g A y) := by
  first
  | exact _root_.DualBasedProximalGradient.exists_isGreatest_dual
  | exact _root_.DualBasedProximalGradient.exists_isGreatest_dual (f := f) (g := g) (A := A) (σ := σ) (h_problem := h_problem)
  | solve | apply _root_.DualBasedProximalGradient.exists_isGreatest_dual <;> assumption
  | solve | symm; apply _root_.DualBasedProximalGradient.exists_isGreatest_dual <;> assumption

#print axioms recovered_50
alias «exists_isGreatest_dual_based_proximal_gradient_lagrange_dual_objective_primal» := recovered_50
end


end


end Recovery_F_3e6737aa19934fed7c00d9ba
