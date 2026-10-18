import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_27
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6c33fbb8428663cfdf1659b9

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name






-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open WithLp

section

variable {E : Type*} [NormedAddCommGroup E]


private lemma recovered_0
    (D : Set E) (x x' : E)
    (hcmp : ∀ {y z : E}, y ∈ D → z ∈ D →
      (‖y - x‖ ≤ ‖z - x‖ ↔ ‖y - x'‖ ≤ ‖z - x'‖)) :
    P[D] x = P[D] x' := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_27.0.projection_mapping_eq_of_pairwise_norm_comparison")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_27.0.projection_mapping_eq_of_pairwise_norm_comparison") (D := D) (x := x) (x' := x') (hcmp := hcmp)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_27.0.projection_mapping_eq_of_pairwise_norm_comparison") <;> assumption

#print axioms recovered_0
end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


private lemma recovered_1
    {a : E} {b μ : ℝ} {x y z : E}
    (hy : y ∈ (hyperplane a b : Set E))
    (hz : z ∈ (hyperplane a b : Set E)) :
    ‖y - x‖ ≤ ‖z - x‖ ↔ ‖y - (x - μ • a)‖ ≤ ‖z - (x - μ • a)‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_27.0.norm_le_norm_sub_smul_iff_of_mem_hyperplane")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_27.0.norm_le_norm_sub_smul_iff_of_mem_hyperplane") (a := a) (b := b) (μ := μ) (x := x) (y := y) (z := z) (hy := hy) (hz := hz)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_27.0.norm_le_norm_sub_smul_iff_of_mem_hyperplane") <;> assumption

#print axioms recovered_1

lemma recovered_2
    (a : E) (b : ℝ) (D : Set E) (x : E) (μ : ℝ)
    (hD : D ⊆ (hyperplane a b : Set E)) :
    P[D] x = P[D] (x - μ • a) := by
  first
  | exact _root_.projection_mapping_eq_shifted_projection_mapping_of_subset_hyperplane
  | exact _root_.projection_mapping_eq_shifted_projection_mapping_of_subset_hyperplane (a := a) (b := b) (D := D) (x := x) (μ := μ) (hD := hD)
  | solve | apply _root_.projection_mapping_eq_shifted_projection_mapping_of_subset_hyperplane <;> assumption

#print axioms recovered_2

theorem recovered_3
    (a : E) (b : ℝ) (C : Set E) (x : E) (μ : ℝ)
    (hproj_nonempty : (P[C] (x - μ • a)).Nonempty)
    (hμ : P[C] (x - μ • a) ⊆ (hyperplane a b : Set E)) :
    P[((hyperplane a b : Set E) ∩ C)] x =
      P[C] (x - μ • a) := by
  first
  | exact _root_.projection_mapping_hyperplane_inter_eq_shifted_projection_mapping
  | exact _root_.projection_mapping_hyperplane_inter_eq_shifted_projection_mapping (a := a) (b := b) (C := C) (x := x) (μ := μ) (hproj_nonempty := hproj_nonempty) (hμ := hμ)
  | solve | apply _root_.projection_mapping_hyperplane_inter_eq_shifted_projection_mapping <;> assumption

#print axioms recovered_3
end

section

variable {ι : Type*} [Fintype ι]

local notation "X" => ι → ℝ
local notation "E" => EuclideanSpace ℝ ι

/-  Helper for Theorem 6.27: pulling the coordinate hyperplane back along `ofLp` recovers the
intrinsic Euclidean hyperplane. -/

lemma recovered_4 (a : X) (b : ℝ) :
    ((fun y : E ↦ y.ofLp) ⁻¹' coordinateHyperplane a b) =
      (hyperplane (toLp 2 a) b : Set E) := by
  first
  | exact _root_.preimage_coordinateHyperplane_eq_hyperplane
  | exact _root_.preimage_coordinateHyperplane_eq_hyperplane (a := a) (b := b)
  | solve | apply _root_.preimage_coordinateHyperplane_eq_hyperplane <;> assumption

#print axioms recovered_4

theorem recovered_5
    (a : X) (b : ℝ) (C : Set X) (x : E) (μ : ℝ)
    (hproj_nonempty : (P[((fun y : E ↦ y.ofLp) ⁻¹' C)] (x - μ • toLp 2 a)).Nonempty)
    (hμ : P[((fun y : E ↦ y.ofLp) ⁻¹' C)] (x - μ • toLp 2 a) ⊆
      ((fun y : E ↦ y.ofLp) ⁻¹' coordinateHyperplane a b)) :
    P[((fun y : E ↦ y.ofLp) ⁻¹' (coordinateHyperplane a b ∩ C))] x =
      P[((fun y : E ↦ y.ofLp) ⁻¹' C)] (x - μ • toLp 2 a) := by
  first
  | exact _root_.projection_mapping_coordinateHyperplane_inter_eq_shifted
  | exact _root_.projection_mapping_coordinateHyperplane_inter_eq_shifted (a := a) (b := b) (C := C) (x := x) (μ := μ) (hproj_nonempty := hproj_nonempty) (hμ := hμ)
  | solve | apply _root_.projection_mapping_coordinateHyperplane_inter_eq_shifted <;> assumption

#print axioms recovered_5
omit [Fintype ι] in
/-  Helper for Theorem 6.27: a nonempty coordinate box stays nonempty after pulling it back to the
Euclidean owner along `ofLp`. -/

lemma recovered_6 (l u : ι → EReal)
    (hbox : (Box[l,u] : Set X).Nonempty) :
    (((fun y : E ↦ y.ofLp) ⁻¹' Box[l,u]) : Set E).Nonempty := by
  first
  | exact _root_.preimage_box_nonempty_of_box_nonempty
  | exact _root_.preimage_box_nonempty_of_box_nonempty (l := l) (u := u) (hbox := hbox)
  | solve | apply _root_.preimage_box_nonempty_of_box_nonempty <;> assumption

#print axioms recovered_6

theorem recovered_7
    (a : X) (b : ℝ) (l u : ι → EReal) (x : E) (μ : ℝ)
    (hμ : P[((fun y : E ↦ y.ofLp) ⁻¹' Box[l,u])] (x - μ • toLp 2 a) ⊆
      ((fun y : E ↦ y.ofLp) ⁻¹' coordinateHyperplane a b)) :
    P[((fun y : E ↦ y.ofLp) ⁻¹' (coordinateHyperplane a b ∩ Box[l,u]))] x =
      P[((fun y : E ↦ y.ofLp) ⁻¹' Box[l,u])] (x - μ • toLp 2 a) := by
  first
  | exact _root_.projection_mapping_hyperplane_inter_box_eq_shifted_box
  | exact _root_.projection_mapping_hyperplane_inter_box_eq_shifted_box (a := a) (b := b) (l := l) (u := u) (x := x) (μ := μ) (hμ := hμ)
  | solve | apply _root_.projection_mapping_hyperplane_inter_box_eq_shifted_box <;> assumption

#print axioms recovered_7
end


end


end Recovery_F_6c33fbb8428663cfdf1659b9
