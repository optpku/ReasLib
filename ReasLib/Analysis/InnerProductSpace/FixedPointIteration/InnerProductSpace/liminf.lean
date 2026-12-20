/-
Copyright (c) 2025 Yifan Bai, Yantao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, fixed-point-iterations-in-lean, Yifan Bai, Yantao Li
Source: https://github.com/TTony2019/fixed-point-iterations-in-lean
-/
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import ReasLib.Analysis.Order.LiminfLimsup

/-!
# Extended-real limit inferior of norms

Multiplication by a fixed norm commutes with the extended-real limit inferior
of a sequence of norms.
-/

open Filter

/-- Multiplying each norm `‖x n‖` by the fixed norm `‖p‖` multiplies their extended-real
limit inferior by `‖p‖`. -/
lemma EReal.liminf_mul_const {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) (p : E) :
  liminf (fun n ↦ Real.toEReal (‖x n‖ * ‖p‖)) atTop
  = (liminf (fun n ↦ Real.toEReal ‖x n‖) atTop) * Real.toEReal ‖p‖ := by
  simpa only [EReal.coe_mul, mul_comm (Real.toEReal ‖p‖)] using
    (EReal.liminf_const_mul_of_nonneg_of_ne_top
      (f := atTop) (u := fun n => Real.toEReal ‖x n‖)
      (EReal.coe_nonneg.mpr (norm_nonneg p)) (EReal.coe_ne_top ‖p‖))
