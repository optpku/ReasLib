import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_26
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_75150142e0fe36f18f1073ee

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name







-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open scoped Matrix
open scoped RealInnerProductSpace
open WithLp (toLp ofLp)

/- Lemma 6.26 is `source-facing`: it records explicit singleton formulas for the Chapter 6
projection owner `P[C]` from Theorem 6.24 on five standard closed convex subsets of `ℝ^n`. The
source formulas are Euclidean orthogonal projections, so the coordinate cases are stated on
`EuclideanSpace ℝ ι` and expose coordinates through `ofLp`; raw function spaces `ι → ℝ` carry
Lean's default `Pi` norm and would state a different projection problem. The item is split into
five atomic projection identities rather than packaged into one conjunction-valued statement. For
the box case, the source-facing owner is Chapter 1's `Box[ℓ,u]` pulled back along `ofLp`; the
pointwise interval `Set.Icc` is only the canonical finite-endpoint view, obtained through
`box_eq_Icc`, while the scalar clamping still uses the owner-level interval projection
`Set.projIcc`. The affine-system special case reuses the Chapter 2 owner
`affine_linear_constraint_set`, again pulled back along `ofLp` to the Euclidean owner. -/

section

variable {ι : Type*} [Fintype ι]

local notation "X" => ι → ℝ
local notation "E" => EuclideanSpace ℝ ι

/-  Helper for Lemma 6.26: the orthant truncation residual has nonpositive scalar product with any
nonnegative scalar displacement. -/

lemma recovered_0 (x y : ℝ) (hy : 0 ≤ y) :
    (x - x⁺) * (y - x⁺) ≤ 0 := by
  first
  | exact _root_.posPart_sub_mul_nonpos_of_nonneg
  | exact _root_.posPart_sub_mul_nonpos_of_nonneg (x := x) (y := y) (hy := hy)
  | solve | apply _root_.posPart_sub_mul_nonpos_of_nonneg <;> assumption

#print axioms recovered_0

lemma recovered_1
    (l u x y : ℝ) (hlu : l ≤ u) (hy : y ∈ Set.Icc l u) :
    (x - ((Set.projIcc l u hlu x : Set.Icc l u) : ℝ)) *
      (y - ((Set.projIcc l u hlu x : Set.Icc l u) : ℝ)) ≤ 0 := by
  first
  | exact _root_.projIcc_sub_mul_nonpos_of_mem_Icc
  | exact _root_.projIcc_sub_mul_nonpos_of_mem_Icc (l := l) (u := u) (x := x) (y := y) (hlu := hlu) (hy := hy)
  | solve | apply _root_.projIcc_sub_mul_nonpos_of_mem_Icc <;> assumption

#print axioms recovered_1

lemma recovered_2 (x : E) :
    P[((fun y : E ↦ y.ofLp) ⁻¹' Set.Ici (0 : X))] x =
      {WithLp.toLp (p := (2 : ENNReal)) x.ofLp⁺} := by
  first
  | exact _root_.projection_mapping_nonnegativeOrthant_eq_singleton_coordinatewisePosPart
  | exact _root_.projection_mapping_nonnegativeOrthant_eq_singleton_coordinatewisePosPart (x := x)
  | solve | apply _root_.projection_mapping_nonnegativeOrthant_eq_singleton_coordinatewisePosPart <;> assumption

#print axioms recovered_2

lemma recovered_3
    (l u : ι → ℝ) (hlu : ∀ i, l i ≤ u i) (x : E) :
    P[((fun y : E ↦ y.ofLp) ⁻¹' Box[(fun i ↦ (l i : EReal)), fun i ↦ (u i : EReal)])] x =
      {WithLp.toLp (p := (2 : ENNReal))
        (fun i ↦ ((Set.projIcc (l i) (u i) (hlu i) (x.ofLp i) : Set.Icc (l i) (u i)) : ℝ))} := by
  first
  | exact _root_.projection_mapping_box_eq_singleton_coordinatewiseClamp
  | exact _root_.projection_mapping_box_eq_singleton_coordinatewiseClamp (l := l) (u := u) (hlu := hlu) (x := x)
  | solve | apply _root_.projection_mapping_box_eq_singleton_coordinatewiseClamp <;> assumption

#print axioms recovered_3

lemma recovered_4
    (l u : ι → ℝ) (hlu : ∀ i, l i ≤ u i) (x : E) :
    P[((fun y : E ↦ y.ofLp) ⁻¹' Set.Icc l u)] x =
      {WithLp.toLp (p := (2 : ENNReal))
        (fun i ↦ ((Set.projIcc (l i) (u i) (hlu i) (x.ofLp i) : Set.Icc (l i) (u i)) : ℝ))} := by
  first
  | exact _root_.projection_mapping_Icc_eq_singleton_coordinatewiseClamp
  | exact _root_.projection_mapping_Icc_eq_singleton_coordinatewiseClamp (l := l) (u := u) (hlu := hlu) (x := x)
  | solve | apply _root_.projection_mapping_Icc_eq_singleton_coordinatewiseClamp <;> assumption

#print axioms recovered_4
end

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "X" => κ → ℝ
local notation "E" => EuclideanSpace ℝ κ
local notation "F" => ι → ℝ

local instance recovered_5 : DecidableEq ι := Classical.decEq ι

/-  Helper for Lemma 6.26: the affine correction point satisfies the linear equations
`A y = b`. -/

example : @recovered_5 = @_root_.instDecidableEqLemma626 := rfl
#print axioms recovered_5

lemma recovered_6
    (A : Matrix ι κ ℝ) (hAA : Invertible (A * Aᵀ)) (b : F) (x : X) :
    A *ᵥ (x - Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x - b))) = b := by
  first
  | exact _root_.affine_correction_mulVec_eq
  | exact _root_.affine_correction_mulVec_eq (A := A) (hAA := hAA) (b := b) (x := x)
  | solve | apply _root_.affine_correction_mulVec_eq <;> assumption

#print axioms recovered_6

lemma recovered_7
    (A : Matrix ι κ ℝ) (hAA : Invertible (A * Aᵀ)) (b : F) (x y : X)
    (hy : A *ᵥ y = b) :
    dotProduct
      (y - (x - Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x - b))))
      (Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x - b))) = 0 := by
  first
  | exact _root_.affine_correction_residual_orthogonal_to_feasible_directions
  | exact _root_.affine_correction_residual_orthogonal_to_feasible_directions (A := A) (hAA := hAA) (b := b) (x := x) (y := y) (hy := hy)
  | solve | apply _root_.affine_correction_residual_orthogonal_to_feasible_directions <;> assumption

#print axioms recovered_7

lemma recovered_8
    (A : Matrix ι κ ℝ) (hAA : Invertible (A * Aᵀ)) (b : F) (x : E) :
    P[((fun y : E ↦ y.ofLp) ⁻¹' affine_linear_constraint_set A b)] x =
      {WithLp.toLp (p := (2 : ENNReal))
        (x.ofLp - Aᵀ *ᵥ (((A * Aᵀ)⁻¹) *ᵥ (A *ᵥ x.ofLp - b)))} := by
  first
  | exact _root_.projection_mapping_affineLinearConstraintSet_eq_singleton
  | exact _root_.projection_mapping_affineLinearConstraintSet_eq_singleton (A := A) (hAA := hAA) (b := b) (x := x)
  | solve | apply _root_.projection_mapping_affineLinearConstraintSet_eq_singleton <;> assumption

#print axioms recovered_8
end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-  Helper for Lemma 6.26: outside a closed ball, the radial truncation point lies on the ball. -/

lemma recovered_9
    (c x : E) (r : ℝ) (hr : 0 ≤ r) (hx : r < ‖x - c‖) :
    c + (r / ‖x - c‖) • (x - c) ∈ Metric.closedBall c r := by
  first
  | exact _root_.radial_retraction_mem_closedBall_of_lt_norm
  | exact _root_.radial_retraction_mem_closedBall_of_lt_norm (c := c) (x := x) (r := r) (hr := hr) (hx := hx)
  | solve | apply _root_.radial_retraction_mem_closedBall_of_lt_norm <;> assumption

#print axioms recovered_9

lemma recovered_10
    (c x y : E) (r : ℝ) (hr : 0 ≤ r) (hy : y ∈ Metric.closedBall c r) (hx : r < ‖x - c‖) :
    ‖x - (c + (r / ‖x - c‖) • (x - c))‖ ≤ ‖x - y‖ := by
  first
  | exact _root_.radial_retraction_distance_le_of_mem_closedBall
  | exact _root_.radial_retraction_distance_le_of_mem_closedBall (c := c) (x := x) (y := y) (r := r) (hr := hr) (hy := hy) (hx := hx)
  | solve | apply _root_.radial_retraction_distance_le_of_mem_closedBall <;> assumption

#print axioms recovered_10

lemma recovered_11
    (c x : E) (r : ℝ) (hr : 0 ≤ r) :
    P[Metric.closedBall c r] x = {c + (r / max ‖x - c‖ r) • (x - c)} := by
  first
  | exact _root_.projection_mapping_closedBall_eq_singleton_radialRetraction
  | exact _root_.projection_mapping_closedBall_eq_singleton_radialRetraction (c := c) (x := x) (r := r) (hr := hr)
  | solve | apply _root_.projection_mapping_closedBall_eq_singleton_radialRetraction <;> assumption

#print axioms recovered_11
end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-  Helper for Lemma 6.26: a half-space is convex because the defining inner-product inequality is
preserved under convex combinations. -/

private lemma recovered_12 (a : E) (α : ℝ) : Convex ℝ (halfSpace a α) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_26.0.convex_halfSpace_owner")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_26.0.convex_halfSpace_owner") (a := a) (α := α)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_26.0.convex_halfSpace_owner") <;> assumption

#print axioms recovered_12

private lemma recovered_13
    (a x : E) (α : ℝ) (ha : a ≠ 0) :
    x - (((inner ℝ a x - α) / ‖a‖ ^ (2 : ℕ)) • a) ∈ halfSpace a α := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_26.0.halfSpace_active_correction_mem")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_26.0.halfSpace_active_correction_mem") (a := a) (x := x) (α := α) (ha := ha)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_26.0.halfSpace_active_correction_mem") <;> assumption

#print axioms recovered_13

private lemma recovered_14
    (a x y : E) (α : ℝ) (ha : a ≠ 0) (hy : y ∈ halfSpace a α) (hx : α < inner ℝ a x) :
    ‖x - (x - (((inner ℝ a x - α) / ‖a‖ ^ (2 : ℕ)) • a))‖ ≤ ‖x - y‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_26.0.halfSpace_active_correction_distance_le")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_26.0.halfSpace_active_correction_distance_le") (a := a) (x := x) (y := y) (α := α) (ha := ha) (hy := hy) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_26.0.halfSpace_active_correction_distance_le") <;> assumption

#print axioms recovered_14

private lemma recovered_15
    (a x : E) (α : ℝ) (ha : a ≠ 0) :
    P[halfSpace a α] x =
      {x - (((⟪a, x⟫ - α)⁺ / ‖a‖ ^ (2 : ℕ)) • a)} := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_26.0.projection_mapping_halfSpace_eq_singleton_positivePartCorrection")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_26.0.projection_mapping_halfSpace_eq_singleton_positivePartCorrection") (a := a) (x := x) (α := α) (ha := ha)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_26.0.projection_mapping_halfSpace_eq_singleton_positivePartCorrection") <;> assumption

#print axioms recovered_15
end


end


end Recovery_F_75150142e0fe36f18f1073ee
