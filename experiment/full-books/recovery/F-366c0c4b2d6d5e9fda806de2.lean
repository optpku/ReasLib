import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_63
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_366c0c4b2d6d5e9fda806de2

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name





local notation "Λ[" a "]" => primalCounterparts a

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open WithLp (ofLp toLp)
open scoped Gradient

section

variable {ι : Type*} [Fintype ι]

local notation "E" => WithLp 1 (ι → ℝ)
local notation "E₂" => EuclideanSpace ℝ ι
local notation "coordToL1" => (fun z : E₂ ↦ toLp (1 : ENNReal) (ofLp z))
local notation "coordToL2" => (fun x : E ↦ toLp 2 (ofLp x))
local notation "e[" i "]" => (EuclideanSpace.basisFun ι ℝ i : E₂)

/- Algorithm 10.63 is a `bridge/view` item in the chapter's non-Euclidean first-order API.

Domain sampling identifies the three relevant layers already present in the project:
- `source-facing`: the textbook coordinate rule that picks an index
  `i_k ∈ arg max_i |∂ f(x^k) / ∂ x_i|` and moves along the signed basis vector in that coordinate;
- `core/canonical`: the Chapter 10 owner recursion
  `non_euclidean_gradient_method` and admissibility predicate
  `non_euclidean_gradient_method_is_admissible` from Algorithm 10.61 on the primal
  `WithLp 1` model, together with the owner set `Λ[·]`;
- `bridge/view`: the signed active-coordinate vector produced by the selected maximizing index,
  viewed as an `ℓ₁` primal counterpart after transport from the Euclidean coordinate model via
  `coordToL1`, with Proposition 10.60 identifying its `Λ[·]` membership.

The primitive source data here are therefore only the index-selection rule and the resulting
signed basis vector. The generated trajectory is already owned by Algorithm 10.61, so this file
keeps only the coordinate realization of the chosen counterpart and the corresponding textbook
update formulas. For the basis vector itself, the canonical owner is `EuclideanSpace.basisFun`,
while `EuclideanSpace.single i 1` is only its coordinate-level view from Chapter 1. -/

/-  The signed coordinate vector `sgn ((∇ f x)_i) e_i` determined by the selected index `i`. This
is the source-facing coordinate realization of the `ℓ₁` primal counterpart used by Algorithm
10.63. -/

def recovered_0
    (f : E₂ → ℝ) (x : E₂) (i : ι) : E₂ :=
  Real.sign ((∇ f x) i) • e[i]

/-  Expanding `l1_non_euclidean_gradient_counterpart` gives the signed basis vector
`sgn ((∇ f x)_i) e_i`. -/

example : @recovered_0 = @_root_.l1_non_euclidean_gradient_counterpart := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (f : E₂ → ℝ) (x : E₂) (i : ι) :
    l1_non_euclidean_gradient_counterpart f x i =
      Real.sign ((∇ f x) i) • e[i] := by
  first
  | exact _root_.l1_non_euclidean_gradient_counterpart_eq
  | exact _root_.l1_non_euclidean_gradient_counterpart_eq (f := f) (x := x) (i := i)
  | solve | apply _root_.l1_non_euclidean_gradient_counterpart_eq <;> assumption

#print axioms recovered_1

def recovered_2
    (f : E₂ → ℝ) (iSel : ℕ → E₂ → ι) : ℕ → E → E :=
  fun k x ↦
    coordToL1 (l1_non_euclidean_gradient_counterpart f (coordToL2 x) (iSel k (coordToL2 x)))

/-  Evaluating the induced counterpart-selection rule applies
`l1_non_euclidean_gradient_counterpart` to the selected Euclidean coordinate and transports the
result to the primal `ℓ₁` owner space. -/

example : @recovered_2 = @_root_.l1_non_euclidean_gradient_counterpart_rule := rfl
#print axioms recovered_2

@[simp] theorem recovered_3
    (f : E₂ → ℝ) (iSel : ℕ → E₂ → ι) (k : ℕ) (x : E) :
    l1_non_euclidean_gradient_counterpart_rule f iSel k x =
      coordToL1
        (l1_non_euclidean_gradient_counterpart f (coordToL2 x) (iSel k (coordToL2 x))) := by
  first
  | exact _root_.l1_non_euclidean_gradient_counterpart_rule_apply
  | exact _root_.l1_non_euclidean_gradient_counterpart_rule_apply (f := f) (iSel := iSel) (k := k) (x := x)
  | solve | apply _root_.l1_non_euclidean_gradient_counterpart_rule_apply <;> assumption

#print axioms recovered_3

abbrev recovered_4 : E ≃L[ℝ] E₂ :=
  ((WithLp.linearEquiv (1 : ENNReal) ℝ (ι → ℝ)).trans
      (WithLp.linearEquiv (2 : ENNReal) ℝ (ι → ℝ)).symm).toContinuousLinearEquiv

/-  Helper for Algorithm 10.63: `coordToL2ContinuousLinearEquiv` acts by the coordinate transport
`coordToL2`. -/

example : @recovered_4 = @_root_.coordToL2ContinuousLinearEquiv := rfl
#print axioms recovered_4

@[simp] theorem recovered_5 (x : E) :
    coordToL2ContinuousLinearEquiv x = coordToL2 x := by
  first
  | exact _root_.coordToL2ContinuousLinearEquiv_apply
  | exact _root_.coordToL2ContinuousLinearEquiv_apply (x := x)
  | solve | apply _root_.coordToL2ContinuousLinearEquiv_apply <;> assumption

#print axioms recovered_5

@[simp] theorem recovered_6 (x : E₂) :
    coordToL2ContinuousLinearEquiv.symm x = coordToL1 x := by
  first
  | exact _root_.coordToL2ContinuousLinearEquiv_symm_apply
  | exact _root_.coordToL2ContinuousLinearEquiv_symm_apply (x := x)
  | solve | apply _root_.coordToL2ContinuousLinearEquiv_symm_apply <;> assumption

#print axioms recovered_6

private lemma recovered_7 (a : WithLp (⊤ : ENNReal) (ι → ℝ)) :
    ‖LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) (ofLp a))‖ = ‖ofLp a‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_63.0.lpPairingDual_one_operatorNorm_eq_linf")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_63.0.lpPairingDual_one_operatorNorm_eq_linf") (a := a)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_63.0.lpPairingDual_one_operatorNorm_eq_linf") <;> assumption

#print axioms recovered_7

lemma recovered_8
    (a : ι → ℝ) (i : ι) (hmax : ∀ j : ι, |a j| ≤ |a i|) :
    Finset.univ.sup (fun j : ι ↦ ‖a j‖₊) = ‖a i‖₊ := by
  first
  | exact _root_.finite_sup_nnnorm_eq_of_maximizer
  | exact _root_.finite_sup_nnnorm_eq_of_maximizer (a := a) (i := i) (hmax := hmax)
  | solve | apply _root_.finite_sup_nnnorm_eq_of_maximizer <;> assumption

#print axioms recovered_8

lemma recovered_9
    (a : ι → ℝ) (i : ι) (hmax : ∀ j : ι, |a j| ≤ |a i|) :
    ‖toLp (⊤ : ENNReal) a‖ = |a i| := by
  first
  | exact _root_.linf_norm_eq_abs_of_coordinate_maximizer
  | exact _root_.linf_norm_eq_abs_of_coordinate_maximizer (a := a) (i := i) (hmax := hmax)
  | solve | apply _root_.linf_norm_eq_abs_of_coordinate_maximizer <;> assumption

#print axioms recovered_9

private lemma recovered_10 (u v : E₂) :
    ((InnerProductSpace.toDualMap ℝ E₂ v) u : ℝ) = dotProduct (ofLp u) (ofLp v) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_63.0.toDualMap_apply_eq_dotProduct")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_63.0.toDualMap_apply_eq_dotProduct") (u := u) (v := v)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_63.0.toDualMap_apply_eq_dotProduct") <;> assumption

#print axioms recovered_10

lemma recovered_11
    (u : E) (v : E₂) :
    ((InnerProductSpace.toDualMap ℝ E₂ v) (coordToL2 u) : ℝ) =
      LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) (ofLp v)) u := by
  first
  | exact _root_.toDualMap_apply_coordToL2_eq_lpPairingDual_apply
  | exact _root_.toDualMap_apply_coordToL2_eq_lpPairingDual_apply (u := u) (v := v)
  | solve | apply _root_.toDualMap_apply_coordToL2_eq_lpPairingDual_apply <;> assumption

#print axioms recovered_11

lemma recovered_12
    (f : E₂ → ℝ) (x : E) (hf : DifferentiableAt ℝ f (coordToL2 x)) :
    fderiv ℝ (fun y : E ↦ f (coordToL2 y)) x =
      LinearMap.toContinuousLinearMap
        (lpPairingDual (1 : ENNReal) (ofLp (∇ f (coordToL2 x)))) := by
  first
  | exact _root_.fderiv_pullback_coordToL2_eq_lpPairingDual_gradient
  | exact _root_.fderiv_pullback_coordToL2_eq_lpPairingDual_gradient (f := f) (x := x) (hf := hf)
  | solve | apply _root_.fderiv_pullback_coordToL2_eq_lpPairingDual_gradient <;> assumption

#print axioms recovered_12

private lemma recovered_13 (t : ℝ) : Real.sign t * t = |t| := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_63.0.real_sign_mul_eq_abs")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_63.0.real_sign_mul_eq_abs") (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_63.0.real_sign_mul_eq_abs") <;> assumption

#print axioms recovered_13

private lemma recovered_14 (t : ℝ) : ‖Real.sign t‖ ≤ 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_63.0.real_sign_norm_le_one")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_63.0.real_sign_norm_le_one") (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_63.0.real_sign_norm_le_one") <;> assumption

#print axioms recovered_14

theorem recovered_15
    {f : E₂ → ℝ} {x : E₂} {i : ι}
    (hmax : ∀ j : ι, |(∇ f x) j| ≤ |(∇ f x) i|) :
    coordToL1 (l1_non_euclidean_gradient_counterpart f x i) ∈
      Λ[LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) (ofLp (∇ f x)))] := by
  first
  | exact _root_.l1_non_euclidean_gradient_counterpart_mem_primalCounterparts
  | exact _root_.l1_non_euclidean_gradient_counterpart_mem_primalCounterparts (f := f) (x := x) (i := i) (hmax := hmax)
  | solve | apply _root_.l1_non_euclidean_gradient_counterpart_mem_primalCounterparts <;> assumption

#print axioms recovered_15

def recovered_16
    (f : E₂ → ℝ) (L : PosReal) (i : ι) (x : E₂) : E₂ :=
  x - (‖(∇ f x).ofLp‖ / (L : ℝ)) • l1_non_euclidean_gradient_counterpart f x i

/-  Expanding `l1_non_euclidean_gradient_step` recovers the update
`x - (‖∇ f(x)‖_∞ / L) sgn ((∇ f(x))_i) e_i`. -/

example : @recovered_16 = @_root_.l1_non_euclidean_gradient_step := rfl
#print axioms recovered_16

@[simp] theorem recovered_17
    (f : E₂ → ℝ) (L : PosReal) (i : ι) (x : E₂) :
    l1_non_euclidean_gradient_step f L i x =
      x - (‖(∇ f x).ofLp‖ / (L : ℝ)) •
        (Real.sign ((∇ f x) i) • e[i]) := by
  first
  | exact _root_.l1_non_euclidean_gradient_step_eq
  | exact _root_.l1_non_euclidean_gradient_step_eq (f := f) (L := L) (i := i) (x := x)
  | solve | apply _root_.l1_non_euclidean_gradient_step_eq <;> assumption

#print axioms recovered_17
section Trajectory

-- Spell out the Euclidean coordinate type in these section variables.  With a local notation
-- here, Lean may elaborate each occurrence with a fresh, unresolved index type before `ι` is
-- registered as a dependency of the section variable; the unresolved metavariable then
-- contaminates every trajectory theorem below.
variable (f : EuclideanSpace ℝ ι → ℝ)
  (iSel : ℕ → EuclideanSpace ℝ ι → ι)
  (L : ℕ → PosReal) (x0 : EuclideanSpace ℝ ι)

local notation "f₁" => fun x : E ↦ f (coordToL2 x)
local notation "counterpart" => l1_non_euclidean_gradient_counterpart_rule f iSel
local notation "x[" k "]" => non_euclidean_gradient_method f₁ counterpart L (coordToL1 x0) k
local notation "x₂[" k "]" => coordToL2 (x[k])

/-  Helper for Algorithm 10.63: transporting a Euclidean update through `coordToL1` commutes with
subtracting a scaled direction. -/

lemma recovered_18
    (x : E) (a : ℝ) (v : E₂) :
    coordToL1 (coordToL2 x - a • v) = x - a • coordToL1 v := by
  first
  | exact _root_.coordToL1_coordToL2_sub_smul
  | exact _root_.coordToL1_coordToL2_sub_smul (x := x) (a := a) (v := v)
  | solve | apply _root_.coordToL1_coordToL2_sub_smul <;> assumption

#print axioms recovered_18

lemma recovered_19
    (k : ℕ) (x : E)
    (hf : DifferentiableAt ℝ f (coordToL2 x))
    (hmax : ∀ j : ι, |(∇ f (coordToL2 x)) j| ≤ |(∇ f (coordToL2 x)) (iSel k (coordToL2 x))|) :
    counterpart k x ∈ Λ[fderiv ℝ f₁ x] := by
  first
  | exact _root_.coordinate_counterpart_rule_mem_primalCounterparts_at_point
  | exact _root_.coordinate_counterpart_rule_mem_primalCounterparts_at_point (k := k) (x := x) (hf := hf) (hmax := hmax)
  | solve | apply _root_.coordinate_counterpart_rule_mem_primalCounterparts_at_point <;> assumption

#print axioms recovered_19

lemma recovered_20
    (k : ℕ) (Lk : PosReal) (x : E)
    (hf : DifferentiableAt ℝ f (coordToL2 x)) :
    x - (‖fderiv ℝ f₁ x‖ / (Lk : ℝ)) • counterpart k x =
      coordToL1 (l1_non_euclidean_gradient_step f Lk (iSel k (coordToL2 x)) (coordToL2 x)) := by
  first
  | exact _root_.owner_step_eq_coordinate_step_of_differentiable
  | exact _root_.owner_step_eq_coordinate_step_of_differentiable (k := k) (Lk := Lk) (x := x) (hf := hf)
  | solve | apply _root_.owner_step_eq_coordinate_step_of_differentiable <;> assumption

#print axioms recovered_20

lemma recovered_21
    (k : ℕ) (Lk : PosReal) (x : E)
    (hnd : ¬ DifferentiableAt ℝ f (coordToL2 x)) :
    x - (‖fderiv ℝ f₁ x‖ / (Lk : ℝ)) • counterpart k x =
      coordToL1 (l1_non_euclidean_gradient_step f Lk (iSel k (coordToL2 x)) (coordToL2 x)) := by
  first
  | exact _root_.owner_step_eq_coordinate_step_of_not_differentiable
  | exact _root_.owner_step_eq_coordinate_step_of_not_differentiable (k := k) (Lk := Lk) (x := x) (hnd := hnd)
  | solve | apply _root_.owner_step_eq_coordinate_step_of_not_differentiable <;> assumption

#print axioms recovered_21

lemma recovered_22
    {xInit : E₂} (k : ℕ) :
    non_euclidean_gradient_method f₁ counterpart L (coordToL1 xInit) (k + 1) =
      coordToL1
        (l1_non_euclidean_gradient_step f (L k)
          (iSel k
            (coordToL2
              (non_euclidean_gradient_method f₁ counterpart L (coordToL1 xInit) k)))
            (coordToL2
              (non_euclidean_gradient_method f₁ counterpart L (coordToL1 xInit) k))) := by
  first
  | exact _root_.owner_trajectory_succ_eq_coordinate_step
  | exact _root_.owner_trajectory_succ_eq_coordinate_step (xInit := xInit) (k := k)
  | solve | apply _root_.owner_trajectory_succ_eq_coordinate_step <;> assumption

#print axioms recovered_22

lemma recovered_23
    {xInit : E₂}
    (h :
      ∀ k : ℕ,
        DifferentiableAt ℝ f
          (coordToL2 (non_euclidean_gradient_method f₁ counterpart L (coordToL1 xInit) k)) ∧
          ∀ j : ι,
            |(∇ f
                (coordToL2 (non_euclidean_gradient_method f₁ counterpart L (coordToL1 xInit) k)))
                j| ≤
              |(∇ f
                  (coordToL2
                    (non_euclidean_gradient_method f₁ counterpart L (coordToL1 xInit) k)))
                  (iSel k
                    (coordToL2
                      (non_euclidean_gradient_method f₁ counterpart L (coordToL1 xInit) k)))|) :
    non_euclidean_gradient_method_is_admissible
      f₁ counterpart L (coordToL1 xInit) := by
  first
  | exact _root_.coordinate_maximizers_imply_owner_admissibility
  | exact _root_.coordinate_maximizers_imply_owner_admissibility (xInit := xInit) (h := h)
  | solve | apply _root_.coordinate_maximizers_imply_owner_admissibility <;> assumption

#print axioms recovered_23

theorem recovered_24
    (k : ℕ) :
    x[k + 1] =
      coordToL1 (l1_non_euclidean_gradient_step f (L k) (iSel k x₂[k]) x₂[k]) := by
  first
  | exact _root_.non_euclidean_gradient_method_succ_l1_counterpart_rule
  | exact _root_.non_euclidean_gradient_method_succ_l1_counterpart_rule (k := k)
  | solve | apply _root_.non_euclidean_gradient_method_succ_l1_counterpart_rule <;> assumption

#print axioms recovered_24

theorem recovered_25
    (k : ℕ) :
    x[k + 1] =
      coordToL1
        (x₂[k] - (‖(∇ f x₂[k]).ofLp‖ / (L k : ℝ)) •
          (Real.sign ((∇ f x₂[k]) (iSel k x₂[k])) •
            e[iSel k x₂[k]])) := by
  first
  | exact _root_.non_euclidean_gradient_method_update_l1_counterpart_rule
  | exact _root_.non_euclidean_gradient_method_update_l1_counterpart_rule (k := k)
  | solve | apply _root_.non_euclidean_gradient_method_update_l1_counterpart_rule <;> assumption

#print axioms recovered_25

theorem recovered_26
    (h :
      ∀ k : ℕ,
        DifferentiableAt ℝ f x₂[k] ∧
          ∀ j : ι, |(∇ f x₂[k]) j| ≤ |(∇ f x₂[k]) (iSel k x₂[k])|) :
    non_euclidean_gradient_method_is_admissible
      f₁ counterpart L (coordToL1 x0) := by
  first
  | exact _root_.non_euclidean_gradient_method_is_admissible_of_coordinate_maximizers
  | exact _root_.non_euclidean_gradient_method_is_admissible_of_coordinate_maximizers (h := h)
  | solve | apply _root_.non_euclidean_gradient_method_is_admissible_of_coordinate_maximizers <;> assumption

#print axioms recovered_26

theorem recovered_27
    (h :
      ∀ k : ℕ, ∀ j : ι, |(∇ f x₂[k]) j| ≤ |(∇ f x₂[k]) (iSel k x₂[k])|)
    (k : ℕ) :
    coordToL1 (l1_non_euclidean_gradient_counterpart f x₂[k] (iSel k x₂[k])) ∈
      Λ[LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) (ofLp (∇ f x₂[k])))] := by
  first
  | exact _root_.coordinate_counterpart_mem_primalCounterparts
  | exact _root_.coordinate_counterpart_mem_primalCounterparts (h := h) (k := k)
  | solve | apply _root_.coordinate_counterpart_mem_primalCounterparts <;> assumption

#print axioms recovered_27
end Trajectory

end


end


end Recovery_F_366c0c4b2d6d5e9fda806de2
