import Lean
import Mathlib
import Analysis2_Tao_2022.Chap06.section08
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d41da020cd1bb6f2dd0f95df



section Chap06
section Section08

namespace IsContDiffImplicitAt

/-  Compatibility reconstruction of the pre-4.30 implicit-function data, preserving the
`(x, f x)` target-coordinate order used by this chapter. -/

def recovered_0
    {𝕜 : Type*} [RCLike 𝕜]
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
    {n : WithTop ℕ∞} {f : E × F → G} {f' : E × F →L[𝕜] G} {a : E × F}
    (h : IsContDiffImplicitAt n f f' a) :
    ImplicitFunctionData 𝕜 (E × F) E G where
  leftFun := Prod.fst
  leftDeriv := ContinuousLinearMap.fst 𝕜 E F
  rightFun := f
  rightDeriv := f'
  pt := a
  hasStrictFDerivAt_leftFun := by fun_prop
  hasStrictFDerivAt_rightFun := h.contDiffAt.hasStrictFDerivAt' h.hasFDerivAt h.ne_zero
  range_leftDeriv := LinearMap.range_eq_top_of_surjective _ fun x ↦ ⟨(x, 0), rfl⟩
  range_rightDeriv := by
    apply top_unique
    rw [← LinearMap.range_eq_top_of_surjective _ h.bijective.surjective]
    exact LinearMap.range_comp_le_range _ _
  isCompl_ker := by
    apply IsCompl.of_eq
    · ext ⟨x, y⟩
      rw [Submodule.mem_inf, Submodule.mem_bot, LinearMap.mem_ker,
        ContinuousLinearMap.coe_fst, LinearMap.coe_fst, LinearMap.mem_ker, Prod.ext_iff,
        ← h.bijective.injective.eq_iff]
      simp +contextual [Prod.mk_zero_zero]
    · ext x
      simp only [Submodule.mem_sup, Submodule.mem_top, iff_true]
      obtain ⟨y, hy⟩ := h.bijective.surjective (f' x)
      exact ⟨(0, y), by simp, x - (0, y), by simp [map_sub, ← hy], by abel⟩


example : @IsContDiffImplicitAt.recovered_0 = @_root_.IsContDiffImplicitAt.implicitFunctionData := rfl
#print axioms IsContDiffImplicitAt.recovered_0
end IsContDiffImplicitAt

/-  Definition 6.16 (Graph of a function): for `f : ℝ^n → ℝ`, the graph of `f` is
the subset `{(x, f x) : x ∈ ℝ^n}` of `ℝ^(n+1)`. -/

def recovered_1 {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  Set.range (fun x => Fin.snoc x (f x))

/-  Definition 6.17 (Vertical line test): a subset `S ⊆ ℝ²` is the graph of some
function `f : ℝ → ℝ` if and only if for every `x : ℝ` there exists a unique
`y : ℝ` such that `(x, y) ∈ S`. -/

example : @recovered_1 = @_root_.graphOfFunction := rfl
#print axioms recovered_1

theorem recovered_2 (S : Set (ℝ × ℝ)) :
    (∃ f : ℝ → ℝ, S = Set.range (fun x => (x, f x))) ↔
      ∀ x : ℝ, ∃! y : ℝ, (x, y) ∈ S := by
  first
  | exact _root_.verticalLineTest
  | solve | apply _root_.verticalLineTest <;> assumption

#print axioms recovered_2

def recovered_3 (n : ℕ) (g : (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  {x | g x = 0}

/-  Definition 6.19 (Critical point): for a differentiable function
`f : ℝ^n → ℝ`, a point `x₀` is a critical point of `f` when `∇ f(x₀) = 0`.
In finite-dimensional coordinates, this is expressed as differentiability at `x₀`
and vanishing Fréchet derivative there. -/

example : @recovered_3 = @_root_.hypersurfaceDefinedBy := rfl
#print axioms recovered_3

def recovered_4 {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x₀ : Fin n → ℝ) : Prop :=
  DifferentiableAt ℝ f x₀ ∧ fderiv ℝ f x₀ = 0

/-  The coordinate-direction derivative of a scalar function on `ℝ^n` within a set. -/

example : @recovered_4 = @_root_.IsCriticalPoint := rfl
#print axioms recovered_4

noncomputable def recovered_5 {n : ℕ} (f : (Fin n → ℝ) → ℝ) (s : Set (Fin n → ℝ))
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (fderivWithin ℝ f s x) (Pi.single i 1)

/-  Helper for Theorem 6.11: a continuous linear map `ℝ →L[ℝ] ℝ` is bijective if it is nonzero
at `1`. -/

example : @recovered_5 = @_root_.partialDerivWithin := rfl
#print axioms recovered_5

lemma recovered_6
    (L : ℝ →L[ℝ] ℝ) (hL : L 1 ≠ 0) : Function.Bijective L := by
  first
  | exact _root_.helperForTheorem_6_11_realLinearMap_bijective_of_map_one_ne_zero
  | solve | apply _root_.helperForTheorem_6_11_realLinearMap_bijective_of_map_one_ne_zero <;> assumption

#print axioms recovered_6

lemma recovered_7
    {n : ℕ}
    {E : Set (Fin (n + 1) → ℝ)}
    {f : (Fin (n + 1) → ℝ) → ℝ}
    {y' : Fin n → ℝ}
    {yLast : ℝ}
    (hEopen : IsOpen E)
    (hf : ContDiffOn ℝ 1 f E)
    (hy : Fin.snoc y' yLast ∈ E)
    (hpartial : partialDerivWithin f E (Fin.snoc y' yLast) (Fin.last n) ≠ 0) :
    (fderiv ℝ f (Fin.snoc y' yLast)) (Pi.single (Fin.last n) 1) ≠ 0 := by
  first
  | exact _root_.helperForTheorem_6_11_lastPartial_ne_zero_fderiv
  | solve | apply _root_.helperForTheorem_6_11_lastPartial_ne_zero_fderiv <;> assumption

#print axioms recovered_7

lemma recovered_8
    {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ}
    {U : Set (Fin n → ℝ)}
    {V : Set (Fin (n + 1) → ℝ)}
    {g g2 : (Fin n → ℝ) → ℝ}
    (hA : {x | x ∈ V ∧ f x = 0} = (fun x' => Fin.snoc x' (g x')) '' U)
    (hA2 : {x | x ∈ V ∧ f x = 0} = (fun x' => Fin.snoc x' (g2 x')) '' U) :
    ∀ x' ∈ U, g2 x' = g x' := by
  first
  | exact _root_.helperForTheorem_6_11_uniqueness_from_graph_equality
  | solve | apply _root_.helperForTheorem_6_11_uniqueness_from_graph_equality <;> assumption

#print axioms recovered_8

theorem recovered_9
    (n : ℕ)
    (E : Set (Fin (n + 1) → ℝ))
    (f : (Fin (n + 1) → ℝ) → ℝ)
    (y' : Fin n → ℝ)
    (yLast : ℝ)
    (hEopen : IsOpen E)
    (hf : ContDiffOn ℝ 1 f E)
    (hy : Fin.snoc y' yLast ∈ E)
    (hyZero : f (Fin.snoc y' yLast) = 0)
    (hpartial : partialDerivWithin f E (Fin.snoc y' yLast) (Fin.last n) ≠ 0) :
    ∃ U : Set (Fin n → ℝ),
      IsOpen U ∧ y' ∈ U ∧
        ∃ V : Set (Fin (n + 1) → ℝ),
          IsOpen V ∧ Fin.snoc y' yLast ∈ V ∧ V ⊆ E ∧
            let A : ((Fin n → ℝ) → ℝ) → Prop := fun g =>
              g y' = yLast ∧
                {x | x ∈ V ∧ f x = 0} = (fun x' => Fin.snoc x' (g x')) '' U;
            let B : ((Fin n → ℝ) → ℝ) → Prop := fun g =>
              ContDiffOn ℝ 1 g U ∧
                ∀ x' ∈ U, ∀ j : Fin n,
                  partialDerivWithin g U x' j =
                    -(
                      partialDerivWithin f E (Fin.snoc x' (g x')) (Fin.castSucc j) /
                        partialDerivWithin f E (Fin.snoc x' (g x')) (Fin.last n)
                    );
            ∃ g : (Fin n → ℝ) → ℝ,
              A g ∧ B g ∧
                ∀ g2 : (Fin n → ℝ) → ℝ,
                  A g2 → ∀ x' ∈ U, g2 x' = g x' := by
  first
  | exact _root_.implicitFunctionTheorem
  | solve | apply _root_.implicitFunctionTheorem <;> assumption

#print axioms recovered_9

lemma recovered_10
    {m : ℕ}
    {V : Set (Fin m → ℝ)}
    {f : (Fin (m + 1) → ℝ) → ℝ}
    {g : (Fin m → ℝ) → ℝ}
    {x : Fin m → ℝ}
    (hconstraint : ∀ z ∈ V, f (Fin.snoc z (g z)) = 0) :
    (fun z : Fin m → ℝ => f (Fin.snoc z (g z))) =ᶠ[nhdsWithin x V] (fun _ => (0 : ℝ)) := by
  first
  | exact _root_.helperForProposition_6_17_constraintEventuallyEqZero
  | solve | apply _root_.helperForProposition_6_17_constraintEventuallyEqZero <;> assumption

#print axioms recovered_10

noncomputable def recovered_11
    {m : ℕ}
    (g : (Fin m → ℝ) → ℝ)
    (V : Set (Fin m → ℝ))
    (x : Fin m → ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
  ContinuousLinearMap.pi (fun i : Fin (m + 1) =>
    Fin.lastCases (fderivWithin ℝ g V x) (fun k : Fin m => ContinuousLinearMap.proj k) i)

/-  Helper for Proposition 6.17: chain-rule derivative for the constrained composition
`z ↦ f (z, g z)` within `V`. -/

example : @recovered_11 = @_root_.helperForProposition_6_17_DGx := rfl
#print axioms recovered_11

lemma recovered_12
    {m : ℕ}
    {U : Set (Fin (m + 1) → ℝ)}
    {V : Set (Fin m → ℝ)}
    {f : (Fin (m + 1) → ℝ) → ℝ}
    {g : (Fin m → ℝ) → ℝ}
    {x : Fin m → ℝ}
    (hx : x ∈ V)
    (hf : DifferentiableOn ℝ f U)
    (hg : DifferentiableOn ℝ g V)
    (hgraph : ∀ z ∈ V, Fin.snoc z (g z) ∈ U) :
    HasFDerivWithinAt (fun z : Fin m → ℝ => f (Fin.snoc z (g z)))
      ((fderivWithin ℝ f U (Fin.snoc x (g x))).comp (helperForProposition_6_17_DGx g V x)) V x := by
  first
  | exact _root_.helperForProposition_6_17_compositionHasFDerivWithinAt
  | solve | apply _root_.helperForProposition_6_17_compositionHasFDerivWithinAt <;> assumption

#print axioms recovered_12

lemma recovered_13
    {m : ℕ}
    {V : Set (Fin m → ℝ)}
    {g : (Fin m → ℝ) → ℝ}
    {x : Fin m → ℝ}
    (j : Fin m) :
    helperForProposition_6_17_DGx g V x (Pi.single j (1 : ℝ)) =
      Fin.snoc (Pi.single j (1 : ℝ)) (partialDerivWithin g V x j) := by
  first
  | exact _root_.helperForProposition_6_17_DGxApplyBasis
  | solve | apply _root_.helperForProposition_6_17_DGxApplyBasis <;> assumption

#print axioms recovered_13

lemma recovered_14
    {m : ℕ}
    {V : Set (Fin m → ℝ)}
    {g : (Fin m → ℝ) → ℝ}
    {x : Fin m → ℝ}
    (j : Fin m) :
    Fin.snoc (Pi.single j (1 : ℝ)) (partialDerivWithin g V x j) =
      ((Pi.single (Fin.castSucc j) (1 : ℝ) : Fin (m + 1) → ℝ)) +
        (partialDerivWithin g V x j) •
          (Pi.single (Fin.last m) (1 : ℝ) : Fin (m + 1) → ℝ) := by
  first
  | exact _root_.helperForProposition_6_17_snocBasisDecomposition
  | solve | apply _root_.helperForProposition_6_17_snocBasisDecomposition <;> assumption

#print axioms recovered_14

lemma recovered_15
    {m : ℕ}
    {U : Set (Fin (m + 1) → ℝ)}
    {V : Set (Fin m → ℝ)}
    {f : (Fin (m + 1) → ℝ) → ℝ}
    {g : (Fin m → ℝ) → ℝ}
    (hVopen : IsOpen V)
    (hf : DifferentiableOn ℝ f U)
    (hg : DifferentiableOn ℝ g V)
    (hgraph : ∀ z ∈ V, Fin.snoc z (g z) ∈ U)
    (hconstraint : ∀ z ∈ V, f (Fin.snoc z (g z)) = 0)
    (j : Fin m)
    (x : Fin m → ℝ)
    (hx : x ∈ V) :
    partialDerivWithin f U (Fin.snoc x (g x)) (Fin.castSucc j) +
        partialDerivWithin f U (Fin.snoc x (g x)) (Fin.last m) * partialDerivWithin g V x j =
      0 := by
  first
  | exact _root_.helperForProposition_6_17_linearIdentity
  | solve | apply _root_.helperForProposition_6_17_linearIdentity <;> assumption

#print axioms recovered_15

lemma recovered_16
    (A B C : ℝ)
    (hLinear : A + B * C = 0)
    (hB : B ≠ 0) :
    C = -A / B := by
  first
  | exact _root_.helperForProposition_6_17_solveForPartialG
  | solve | apply _root_.helperForProposition_6_17_solveForPartialG <;> assumption

#print axioms recovered_16

theorem recovered_17
    (m : ℕ)
    (U : Set (Fin (m + 1) → ℝ))
    (f : (Fin (m + 1) → ℝ) → ℝ)
    (V : Set (Fin m → ℝ))
    (g : (Fin m → ℝ) → ℝ)
    (hf : DifferentiableOn ℝ f U)
    (hVopen : IsOpen V)
    (hg : DifferentiableOn ℝ g V)
    (hgraph : ∀ x ∈ V, Fin.snoc x (g x) ∈ U)
    (hconstraint : ∀ x ∈ V, f (Fin.snoc x (g x)) = 0) :
    (∀ j : Fin m, ∀ x ∈ V,
      partialDerivWithin f U (Fin.snoc x (g x)) (Fin.castSucc j) +
          partialDerivWithin f U (Fin.snoc x (g x)) (Fin.last m) *
            partialDerivWithin g V x j =
        0) ∧
      ∀ j : Fin m, ∀ x ∈ V,
        partialDerivWithin f U (Fin.snoc x (g x)) (Fin.last m) ≠ 0 →
          partialDerivWithin g V x j =
            -(partialDerivWithin f U (Fin.snoc x (g x)) (Fin.castSucc j)) /
              partialDerivWithin f U (Fin.snoc x (g x)) (Fin.last m) := by
  first
  | exact _root_.implicitDifferentiationForImplicitConstraint
  | solve | apply _root_.implicitDifferentiationForImplicitConstraint <;> assumption

#print axioms recovered_17

theorem recovered_18
    (m : ℕ)
    (f : (Fin (m + 1) → ℝ) → ℝ)
    (x₀ : Fin (m + 1) → ℝ)
    (hf : ContDiff ℝ 1 f)
    (hx₀ : f x₀ = 0) :
    (∃ j : Fin (m + 1), partialDerivWithin f Set.univ x₀ j ≠ 0) →
      ∃ j : Fin (m + 1),
        partialDerivWithin f Set.univ x₀ j ≠ 0 ∧
          ∃ U : Set (Fin m → ℝ),
            IsOpen U ∧
              ∃ W : Set (Fin (m + 1) → ℝ),
                IsOpen W ∧ x₀ ∈ W ∧
                  ∃ g : (Fin m → ℝ) → ℝ,
                    DifferentiableOn ℝ g U ∧
                      {x | x ∈ W ∧ f x = 0} = (fun x' => j.insertNth (g x') x') '' U := by
  first
  | exact _root_.regularLevelSetAsLocalGraph
  | solve | apply _root_.regularLevelSetAsLocalGraph <;> assumption

#print axioms recovered_18
end Section08
end Chap06



end Recovery_F_d41da020cd1bb6f2dd0f95df
