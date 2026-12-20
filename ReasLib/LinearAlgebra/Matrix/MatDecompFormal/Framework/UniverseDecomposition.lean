/-
Copyright (c) 2026 Wanli Ma, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Wanli Ma, Zichen Wang
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.Induction
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.UniverseDecompositionSquareSubtype

/-!
# Universe Decomposition Instances

This file is the framework entry point for the universe decomposition drivers.
-/

namespace MatDecompFormal.Framework

open Matrix

section CoreDriverPackaging

/--
Data for induction on an ambient type `X` with a map `toX : SubX → X` and a
natural-number measure `μ`. The ambient predicate `P` agrees with `P_sub`
along `toX` and holds outside its image and at measures at most `μ_base`.
Above the cutoff, each `x_sub` has a related predecessor with a smaller
ambient slice. The predicate lifts from that slice to the predecessor and
transports along `r_sub` to `x_sub`.
-/
structure SubtypeInductionInstance (X SubX : Type*) (toX : SubX → X) where
  μ : X → Nat
  μ_base : Nat
  P : X → Prop
  P_sub : SubX → Prop
  P_compat : ∀ (x_sub : SubX), P_sub x_sub ↔ P (toX x_sub)

  r_sub : SubX → SubX → Prop
  IsSliceable_sub : SubX → Prop
  slice_sub : ∀ (x_sub : SubX), IsSliceable_sub x_sub → X

  transport_sub :
    ∀ {x_sub y_sub}, r_sub y_sub x_sub → P_sub y_sub → P_sub x_sub

  lift_from_slice_sub :
    ∀ (x_sub : SubX) (hx : IsSliceable_sub x_sub),
      P (slice_sub x_sub hx) → P_sub x_sub

  /--
  If `μ (toX x_sub) > μ_base`, returns a sliceable predecessor `y_sub` with
  `r_sub y_sub x_sub` whose slice has measure strictly less than `μ (toX x_sub)`.
  -/
  reach_sub :
    ∀ (x_sub : SubX), μ (toX x_sub) > μ_base →
      Σ' (y_sub : SubX), Σ' (hy : IsSliceable_sub y_sub),
        r_sub y_sub x_sub ∧ μ (slice_sub y_sub hy) < μ (toX x_sub)

  /--
  The ambient predicate `P x` holds when `x` lies outside the image of `toX`
  or its measure satisfies `μ x ≤ μ_base`.
  -/
  base_univ :
    ∀ (x : X), (∀ (x_sub : SubX), toX x_sub ≠ x) ∨ μ x ≤ μ_base → P x

namespace SubtypeInductionInstance

variable {X SubX : Type*} {toX : SubX → X}

/--
When the measure of `toX x_sub` exceeds `inst.μ_base`, return the ambient
slice `z` selected by `inst.reach_sub`. Its measure is strictly smaller than
that of `toX x_sub`, and `inst.P z` implies `inst.P (toX x_sub)`.
-/
def descentStep (inst : SubtypeInductionInstance X SubX toX) (x_sub : SubX)
    (h : inst.μ_base < inst.μ (toX x_sub)) :
    Σ' z : X, inst.μ z < inst.μ (toX x_sub) ∧ (inst.P z → inst.P (toX x_sub)) := by
  rcases inst.reach_sub x_sub h with ⟨y_sub, hy, hr, hlt⟩
  exact ⟨inst.slice_sub y_sub hy, hlt,
    fun hz => (inst.P_compat x_sub).1 (inst.transport_sub hr (inst.lift_from_slice_sub y_sub hy hz))⟩

/--
The predicate `inst.P` holds throughout `X` by induction on `inst.μ`.
The base cases are points outside the image of `toX` and points at or below
the cutoff. At a mapped point above the cutoff, apply induction to the
predecessor's smaller slice, lift the result to the predecessor, and
transport it to the mapped-domain point. Predicate compatibility then gives
the ambient conclusion.
-/
theorem prove (inst : SubtypeInductionInstance X SubX toX) :
    ∀ (x : X), inst.P x := by
  let BaseSet : X → Prop := fun x => inst.μ x ≤ inst.μ_base

  refine induction_on_subtype'
    (X := X)
    SubX toX
    inst.μ (· < ·) wellFounded_lt
    inst.P
    inst.P_sub
    inst.P_compat
    (r_sub := inst.r_sub)
    (IsSliceable_sub := inst.IsSliceable_sub)
    (slice_sub := inst.slice_sub)
    (transport_sub := inst.transport_sub)
    (lift_from_slice_sub := inst.lift_from_slice_sub)
    (BaseSet := BaseSet)
    (reach_sub := by
      intro x_sub h_not_base
      have h_gt : inst.μ (toX x_sub) > inst.μ_base :=
        Nat.lt_of_not_ge h_not_base
      rcases inst.reach_sub x_sub h_gt with ⟨y_sub, hy, h_r, h_prog⟩
      exact ⟨y_sub, hy, h_r, h_prog⟩)
    (base_univ := by
      intro x hx
      simpa [BaseSet] using inst.base_univ x hx)

end SubtypeInductionInstance

end CoreDriverPackaging

section Specializations

/-- Rectangular specialization: `X = RectUniverse R`, `SubX = PosRectUniverse R`. -/
abbrev RectSubtypeInductionInstance (R : Type*) :=
  SubtypeInductionInstance (X := RectUniverse R)
    (SubX := PosRectUniverse R) (toX := Subtype.val)

namespace RectSubtypeInductionInstance

variable {R : Type*} (inst : RectSubtypeInductionInstance R)

/--
The predicate `inst.P` holds at `RectUniverse.ofMatrix A` for every rectangular
matrix `A` whose row and column index types each have a `Fintype`,
`DecidableEq`, and `LinearOrder` instance.
-/
theorem prove_for_matrix :
    ∀ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
      [Fintype κ] [DecidableEq κ] [LinearOrder κ],
      (A : Matrix ι κ R) → inst.P (RectUniverse.ofMatrix A) := by
  intro ι κ _ _ _ _ _ _ A
  exact (SubtypeInductionInstance.prove inst) (RectUniverse.ofMatrix A)

end RectSubtypeInductionInstance

/-- Square specialization: `X = SquareUniverse R`, `SubX = PosSquareUniverse R`. -/
abbrev SquareSubtypeInductionInstance (R : Type*) :=
  SubtypeInductionInstance (X := SquareUniverse R)
    (SubX := PosSquareUniverse R) (toX := Subtype.val)

namespace SquareSubtypeInductionInstance

variable {R : Type*} (inst : SquareSubtypeInductionInstance R)

/--
The predicate `inst.P` holds at `SquareUniverse.ofMatrix A` for every square
matrix `A` whose common index type has a `Fintype`, `DecidableEq`, and
`LinearOrder` instance.
-/
theorem prove_for_matrix :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι],
      (A : Matrix ι ι R) → inst.P (SquareUniverse.ofMatrix A) := by
  intro ι _ _ _ A
  exact (SubtypeInductionInstance.prove (inst := inst)) (SquareUniverse.ofMatrix A)

end SquareSubtypeInductionInstance

end Specializations

end MatDecompFormal.Framework
