import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_72d72a356523d3eab902d188

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name





-- Declarations for this item will be appended below by the statement pipeline.

open WithLp
open scoped BigOperators

noncomputable section

section

variable {ι : Type*}

local notation "coord" => WithLp.equiv (2 : ENNReal) (ι → ℝ)
local notation "E" => EuclideanSpace ℝ ι

/-
Definition 6.6 is `source-facing` in the separable finite-product penalty domain. Sampling the
nearby chapter owners `Box[ℓ,u]` from Chapter 1, `extendedIndicator` from Chapter 2,
`softThreshold` from Definition 6.3, and `twoSidedSoftThreshold` from Definition 6.5 shows that
the primitive data are:

- a finite index family of nonnegative weights `ω : ι → NNReal`,
- a finite index family of extended nonnegative box half-widths `α : ι → ENNReal`.

The source-facing owners therefore remain the weighted box-constrained set and its penalty on the
canonical finite Euclidean product `EuclideanSpace ℝ ι`, while the supporting box data should be
reused from the Chapter 1 owner `Box[ℓ,u]` through the canonical coordinate equivalence
`WithLp.equiv`.
-/


private theorem recovered_0
    (a : ENNReal) (t : ℝ) :
    (-((a : EReal)) ≤ (t : EReal) ∧ (t : EReal) ≤ (a : EReal)) ↔ ENNReal.ofReal |t| ≤ a := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.mem_symmetricInterval_iff")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.mem_symmetricInterval_iff") (a := a) (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.mem_symmetricInterval_iff") <;> assumption

#print axioms recovered_0

private theorem recovered_1 (α : ι → ENNReal) (x : E) :
    x ∈
        (coord ⁻¹'
          Box[fun i ↦ -((α i : EReal)), fun i ↦ (α i : EReal)] : Set E) ↔
      ∀ i, ENNReal.ofReal |x i| ≤ α i := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.mem_symmetricBox_iff")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.mem_symmetricBox_iff") (α := α) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.mem_symmetricBox_iff") <;> assumption

#print axioms recovered_1

private theorem recovered_2
    (a : ENNReal) :
    IsClosed {t : ℝ | ENNReal.ofReal |t| ≤ a} := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.isClosed_scalar_abs_le_ennreal")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.isClosed_scalar_abs_le_ennreal") (a := a)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.isClosed_scalar_abs_le_ennreal") <;> assumption

#print axioms recovered_2

private theorem recovered_3
    (a : ENNReal) :
    Convex ℝ {t : ℝ | ENNReal.ofReal |t| ≤ a} := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.convex_scalar_abs_le_ennreal")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.convex_scalar_abs_le_ennreal") (a := a)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.convex_scalar_abs_le_ennreal") <;> assumption

#print axioms recovered_3

private theorem recovered_4
    (α : ι → ENNReal) :
    IsClosed {x : E | ∀ i, ENNReal.ofReal |x i| ≤ α i} := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.isClosed_symmetric_abs_box")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.isClosed_symmetric_abs_box") (α := α)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.isClosed_symmetric_abs_box") <;> assumption

#print axioms recovered_4

private theorem recovered_5
    (α : ι → ENNReal) :
    Convex ℝ {x : E | ∀ i, ENNReal.ofReal |x i| ≤ α i} := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.convex_symmetric_abs_box")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.convex_symmetric_abs_box") (α := α)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.convex_symmetric_abs_box") <;> assumption

#print axioms recovered_5
variable [Fintype ι]

/-  Helper for Definition 6.6: the weighted `ℓ¹` sublevel set is closed. -/

private theorem recovered_6
    (ω : ι → NNReal) (β : ℝ) :
    IsClosed {x : E | (∑ i, (ω i : ℝ) * |x i|) ≤ β} := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.isClosed_weighted_l1_sublevel")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.isClosed_weighted_l1_sublevel") (ω := ω) (β := β)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.isClosed_weighted_l1_sublevel") <;> assumption

#print axioms recovered_6

private theorem recovered_7
    (ω : ι → NNReal) (β : ℝ) :
    Convex ℝ {x : E | (∑ i, (ω i : ℝ) * |x i|) ≤ β} := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.convex_weighted_l1_sublevel")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.convex_weighted_l1_sublevel") (ω := ω) (β := β)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6.0.convex_weighted_l1_sublevel") <;> assumption

#print axioms recovered_7

def recovered_8
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) : Set E :=
  {x |
    (∑ i, (ω i : ℝ) * |x i|) ≤ β ∧
      x ∈
        (coord ⁻¹' Box[fun i ↦ -((α i : EReal)), fun i ↦ (α i : EReal)] : Set E)}

/-  A point lies in the weighted `ℓ¹` box-constrained set exactly when its weighted `ℓ¹` value is
at most `β` and every coordinate satisfies `|x i| ≤ α i`, with `α i = ∞` allowed. -/

example : @recovered_8 = @_root_.weighted_l1_box_constraint_set := rfl
#print axioms recovered_8

theorem recovered_9
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) (x : E) :
    x ∈ weighted_l1_box_constraint_set ω α β ↔
      (∑ i, (ω i : ℝ) * |x i|) ≤ β ∧ ∀ i, ENNReal.ofReal |x i| ≤ α i := by
  first
  | exact _root_.mem_weighted_l1_box_constraint_set_iff
  | exact _root_.mem_weighted_l1_box_constraint_set_iff (ω := ω) (α := α) (β := β) (x := x)
  | solve | apply _root_.mem_weighted_l1_box_constraint_set_iff <;> assumption

#print axioms recovered_9

theorem recovered_10
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) (hβ : 0 ≤ β) :
    (weighted_l1_box_constraint_set ω α β).Nonempty := by
  first
  | exact _root_.weighted_l1_box_constraint_set_nonempty_of_nonneg
  | exact _root_.weighted_l1_box_constraint_set_nonempty_of_nonneg (ω := ω) (α := α) (β := β) (hβ := hβ)
  | solve | apply _root_.weighted_l1_box_constraint_set_nonempty_of_nonneg <;> assumption

#print axioms recovered_10

theorem recovered_11
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) :
    IsClosed (weighted_l1_box_constraint_set ω α β) := by
  first
  | exact _root_.weighted_l1_box_constraint_set_isClosed
  | exact _root_.weighted_l1_box_constraint_set_isClosed (ω := ω) (α := α) (β := β)
  | solve | apply _root_.weighted_l1_box_constraint_set_isClosed <;> assumption

#print axioms recovered_11

theorem recovered_12
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) :
    Convex ℝ (weighted_l1_box_constraint_set ω α β) := by
  first
  | exact _root_.weighted_l1_box_constraint_set_convex
  | exact _root_.weighted_l1_box_constraint_set_convex (ω := ω) (α := α) (β := β)
  | solve | apply _root_.weighted_l1_box_constraint_set_convex <;> assumption

#print axioms recovered_12

def recovered_13
    (ω : ι → NNReal) (α : ι → ENNReal) : E → EReal :=
  fun x ↦
    ((∑ i, (ω i : ℝ) * |x i| : ℝ) : EReal) +
      extendedIndicator
        ((coord ⁻¹' Box[fun i ↦ -((α i : EReal)), fun i ↦ (α i : EReal)] : Set E)) x

-- Proof sketch: unfold `weighted_l1_box_penalty`; the value is by definition the finite weighted
-- absolute-value sum, viewed in `EReal`, plus the indicator of the symmetric box.
/-  Evaluating `weighted_l1_box_penalty` gives the weighted absolute-value sum plus the indicator
of the symmetric box. -/

example : @recovered_13 = @_root_.weighted_l1_box_penalty := rfl
#print axioms recovered_13

theorem recovered_14
    (ω : ι → NNReal) (α : ι → ENNReal) (x : E) :
    weighted_l1_box_penalty ω α x =
      ((∑ i, (ω i : ℝ) * |x i| : ℝ) : EReal) +
        extendedIndicator {y : E | ∀ i, ENNReal.ofReal |y i| ≤ α i} x := by
  first
  | exact _root_.weighted_l1_box_penalty_apply
  | exact _root_.weighted_l1_box_penalty_apply (ω := ω) (α := α) (x := x)
  | solve | apply _root_.weighted_l1_box_penalty_apply <;> assumption

#print axioms recovered_14

theorem recovered_15
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) :
    weighted_l1_box_constraint_set ω α β =
      (weighted_l1_box_penalty ω α) ⁻¹' Set.Iic (β : EReal) := by
  first
  | exact _root_.weighted_l1_box_constraint_set_eq_sublevel_weighted_l1_box_penalty
  | exact _root_.weighted_l1_box_constraint_set_eq_sublevel_weighted_l1_box_penalty (ω := ω) (α := α) (β := β)
  | solve | apply _root_.weighted_l1_box_constraint_set_eq_sublevel_weighted_l1_box_penalty <;> assumption

#print axioms recovered_15
end


end


end Recovery_F_72d72a356523d3eab902d188
