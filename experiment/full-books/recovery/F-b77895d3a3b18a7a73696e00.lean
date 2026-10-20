import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_5
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.HausdorffDistance
import ReasLib.Analysis.Convex.DistancePotential
import ReasLib.Analysis.Normed.Convex
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b77895d3a3b18a7a73696e00

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name







                                                                               

universe u

section

open Metric

variable {E : Type u} [NormedAddCommGroup E]

                                                                                               
                 

noncomputable def recovered_0 (C : Set E) : E → ℝ :=
  fun x ↦ (‖x‖ ^ 2 - infDist x C ^ 2) / 2


example : @recovered_0 = (by first | exact @_root_.euclidean_distance_potential | (apply _root_.euclidean_distance_potential <;> assumption) | (intros; apply _root_.euclidean_distance_potential <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (C : Set E) (x : E) :
    euclidean_distance_potential C x = (‖x‖ ^ 2 - infDist x C ^ 2) / 2 := by
  first
  | exact _root_.euclidean_distance_potential_apply
  | exact _root_.euclidean_distance_potential_apply (C := C) (x := x)
  | solve | apply _root_.euclidean_distance_potential_apply <;> assumption
  | solve | symm; apply _root_.euclidean_distance_potential_apply <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2 :
    euclidean_distance_potential (∅ : Set E) = fun x : E ↦ ‖x‖ ^ 2 / 2 := by
  first
  | exact _root_.euclidean_distance_potential_empty
  | solve | apply _root_.euclidean_distance_potential_empty <;> assumption
  | solve | symm; apply _root_.euclidean_distance_potential_empty <;> assumption

#print axioms recovered_2
end

section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                                                             

lemma recovered_3 (x y : E) :
    inner ℝ y x - (‖y‖ ^ 2) / 2 = (‖x‖ ^ 2 - dist x y ^ 2) / 2 := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.DistancePotential.0.affineValue_eq_half_norm_sq_sub_sqDist")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.DistancePotential.0.affineValue_eq_half_norm_sq_sub_sqDist") (x := x) (y := y)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.DistancePotential.0.affineValue_eq_half_norm_sq_sub_sqDist") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.DistancePotential.0.affineValue_eq_half_norm_sq_sub_sqDist") <;> assumption

#print axioms recovered_3

lemma recovered_4 (C : Set E) (x y : E) (hy : y ∈ C) :
    inner ℝ y x - (‖y‖ ^ 2) / 2 ≤ euclidean_distance_potential C x := by
  first
  | exact _root_.affineValue_le_potential
  | exact _root_.affineValue_le_potential (C := C) (x := x) (y := y) (hy := hy)
  | solve | apply _root_.affineValue_le_potential <;> assumption
  | solve | symm; apply _root_.affineValue_le_potential <;> assumption

#print axioms recovered_4

lemma recovered_5 (u x z : E) (a b : ℝ) (hab : a + b = 1) :
    inner ℝ u (a • x + b • z) - (‖u‖ ^ 2) / 2 =
      a * (inner ℝ u x - (‖u‖ ^ 2) / 2) + b * (inner ℝ u z - (‖u‖ ^ 2) / 2) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.DistancePotential.0.affineValue_combo")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.DistancePotential.0.affineValue_combo") (u := u) (x := x) (z := z) (a := a) (b := b) (hab := hab)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.DistancePotential.0.affineValue_combo") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.DistancePotential.0.affineValue_combo") <;> assumption

#print axioms recovered_5

lemma recovered_6 :
    ConvexOn ℝ Set.univ (fun x : E ↦ (‖x‖ ^ 2) / 2) := by
  first
  | exact _root_.half_norm_sq_convexOn_univ
  | solve | apply _root_.half_norm_sq_convexOn_univ <;> assumption
  | solve | symm; apply _root_.half_norm_sq_convexOn_univ <;> assumption

#print axioms recovered_6

theorem recovered_7 (C : Set E) (hC : C.Nonempty) :
    euclidean_distance_potential C =
      fun x ↦ sSup ((fun y : E ↦ inner ℝ y x - (‖y‖ ^ 2) / 2) '' C) := by
  first
  | exact _root_.euclidean_distance_potential_eq_sSup_affine
  | exact _root_.euclidean_distance_potential_eq_sSup_affine (C := C) (hC := hC)
  | solve | apply _root_.euclidean_distance_potential_eq_sSup_affine <;> assumption
  | solve | symm; apply _root_.euclidean_distance_potential_eq_sSup_affine <;> assumption

#print axioms recovered_7

@[simp] theorem recovered_8
    (C : Set E) (hC : C.Nonempty) (x : E) :
    euclidean_distance_potential C x =
      sSup ((fun y : E ↦ inner ℝ y x - (‖y‖ ^ 2) / 2) '' C) := by
  first
  | exact _root_.euclidean_distance_potential_eq_sSup_affine_apply
  | exact _root_.euclidean_distance_potential_eq_sSup_affine_apply (C := C) (hC := hC) (x := x)
  | solve | apply _root_.euclidean_distance_potential_eq_sSup_affine_apply <;> assumption
  | solve | symm; apply _root_.euclidean_distance_potential_eq_sSup_affine_apply <;> assumption

#print axioms recovered_8

theorem recovered_9 (C : Set E) :
    ConvexOn ℝ Set.univ (euclidean_distance_potential C) := by
  first
  | exact _root_.euclidean_distance_potential_convex
  | exact _root_.euclidean_distance_potential_convex (C := C)
  | solve | apply _root_.euclidean_distance_potential_convex <;> assumption
  | solve | symm; apply _root_.euclidean_distance_potential_convex <;> assumption

#print axioms recovered_9
end



end Recovery_F_b77895d3a3b18a7a73696e00
