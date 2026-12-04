module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

/-!
# Antisymmetric flows on finite vertex sets

The net outflow at a vertex is the sum of its signed flows to all vertices. For an
antisymmetric flow, the sum of the net outflows is zero. Consequently, if Kirchhoff's
node law holds outside a set, that set has zero total net outflow.

A unit flow from one set to another satisfies the node law off their union and has
unit net outflow on the source set.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 19.
-/

public section

open scoped BigOperators

universe u

noncomputable section

namespace ProbabilityTheory

variable {E : Type u} [Fintype E]

/-- The net flow emitted from the vertex `x`, namely `∑ y, I x y`. -/
@[expose]
def netFlowAt (I : E → E → ℝ) (x : E) : ℝ :=
  ∑ y : E, I x y

-- Proof sketch: unfold `netFlowAt`; this is exactly the finite sum `∑ y, I x y` from the
-- definition.
/-- Evaluating `netFlowAt I` at `x` gives the sum `∑ y, I x y`. -/
theorem netFlowAt_def (I : E → E → ℝ) (x : E) :
    netFlowAt I x = ∑ y : E, I x y := rfl

/-- The total net flow emitted from the set `A`, namely `∑ x ∈ A, netFlowAt I x`. -/
@[expose]
def netFlowOnSet (I : E → E → ℝ) (A : Set E) : ℝ :=
  open scoped Classical in ∑ x : A, netFlowAt I x

-- Proof sketch: unfold `netFlowOnSet`; summing over the subtype `A` is the same as summing
-- `netFlowAt I x` over all `x ∈ A`.
/-- Evaluating `netFlowOnSet I A` gives the sum of `netFlowAt I x` over `x ∈ A`. -/
theorem netFlowOnSet_def (I : E → E → ℝ) (A : Set E) :
    netFlowOnSet I A = (open scoped Classical in ∑ x : A, netFlowAt I x) := rfl

/-- A map `I : E → E → ℝ` is a flow on `E \ A` if it is antisymmetric and its
net flow vanishes at every vertex outside `A`. In the finite setting, these conditions imply that
the total net flow across `A` is zero. Here `netFlowAt I x = ∑ y, I x y` and
`netFlowOnSet I A = ∑ x ∈ A, netFlowAt I x`. -/
class IsFlowOutside (A : Set E) (I : E → E → ℝ) : Prop where
  /-- The flow is antisymmetric on ordered pairs of vertices. -/
  antisymm : ∀ x y : E, I x y = -I y x
  /-- Kirchhoff's rule away from `A`: the net flow at each `x ∉ A` is zero. -/
  netFlowAt_eq_zero : ∀ ⦃x : E⦄, x ∉ A → netFlowAt I x = 0

/-- The total net flow through all vertices vanishes for an antisymmetric flow. -/
theorem sum_netFlowAt_eq_zero {I : E → E → ℝ}
    (hantisymm : ∀ x y : E, I x y = -I y x) :
    ∑ x : E, netFlowAt I x = 0 := by
  have hsum : ∑ x : E, ∑ y : E, I x y = -∑ x : E, ∑ y : E, I x y := by
    calc
      ∑ x : E, ∑ y : E, I x y = ∑ y : E, ∑ x : E, I x y := by
        rw [Finset.sum_comm]
      _ = ∑ y : E, ∑ x : E, -I y x := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hantisymm x y]
      _ = -∑ y : E, ∑ x : E, I y x := by
        simp_rw [Finset.sum_neg_distrib]
      _ = -∑ x : E, ∑ y : E, I x y := by
        rfl
  have hzero : ∑ x : E, ∑ y : E, I x y = 0 := by
    linarith
  simpa [netFlowAt] using hzero

namespace IsFlowOutside

/-- Kirchhoff's rule on `A`: in the finite setting, the total net flow across `A` vanishes. -/
theorem netFlowOnSet_eq_zero {A : Set E} {I : E → E → ℝ}
    (hI : IsFlowOutside A I) : netFlowOnSet I A = 0 := by
  classical
  have htotal : ∑ x : E, netFlowAt I x = 0 :=
    sum_netFlowAt_eq_zero hI.antisymm
  have hsplit :
      ∑ x : E, netFlowAt I x =
        (∑ x : A, netFlowAt I x) + ∑ x : (Aᶜ : Set E), netFlowAt I x := by
    exact (Fintype.sum_subtype_add_sum_subtype (p := fun x : E ↦ x ∈ A) (netFlowAt I)).symm
  have hcompl : ∑ x : (Aᶜ : Set E), netFlowAt I x = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    exact hI.netFlowAt_eq_zero x.2
  have hA : ∑ x : A, netFlowAt I x = 0 := by
    linarith
  simpa [netFlowOnSet] using hA

end IsFlowOutside

-- Proof sketch: the zero map is antisymmetric and every vertex sum `∑ y, 0` is zero, so it
-- satisfies the defining conditions for a flow on `E \ A`.
/-- The zero map is a flow on `E \ A` for every set `A`. -/
instance instIsFlowOutsideZero (A : Set E) : IsFlowOutside A (fun _ _ : E ↦ 0) where
  antisymm _ _ := by simp
  netFlowAt_eq_zero _ := by simp [netFlowAt]

/-- A unit flow from `A1` to `A0` is a flow on `E \ (A0 ∪ A1)` whose total net flux through the
source set `A1` is `1`. -/
@[expose]
def IsUnitFlowFromTo (A1 A0 : Set E) (I : E → E → ℝ) : Prop :=
  IsFlowOutside (A0 ∪ A1) I ∧ netFlowOnSet I A1 = 1

/-- A map is a unit flow from `A1` to `A0` exactly when it is a flow outside `A0 ∪ A1` and has
unit flux through `A1`. -/
theorem isUnitFlowFromTo_iff (A1 A0 : Set E) (I : E → E → ℝ) :
    IsUnitFlowFromTo A1 A0 I ↔
      IsFlowOutside (A0 ∪ A1) I ∧ netFlowOnSet I A1 = 1 := Iff.rfl

/-- A unit flow from `A1` to `A0` is, in particular, a flow on `E \ (A0 ∪ A1)`. -/
theorem IsUnitFlowFromTo.isFlowOutside {A1 A0 : Set E} {I : E → E → ℝ}
    (hI : IsUnitFlowFromTo A1 A0 I) :
    IsFlowOutside (A0 ∪ A1) I :=
  hI.1

/-- A unit flow from `A1` to `A0` has unit total net flux through `A1`. -/
theorem IsUnitFlowFromTo.netFlowOnSet_eq_one {A1 A0 : Set E} {I : E → E → ℝ}
    (hI : IsUnitFlowFromTo A1 A0 I) :
    netFlowOnSet I A1 = 1 :=
  hI.2

end ProbabilityTheory
