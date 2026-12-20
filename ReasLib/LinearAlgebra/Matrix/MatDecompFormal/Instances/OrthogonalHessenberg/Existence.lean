/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg.Direct

/-!
# Unitary Hessenberg existence by boundary descent

The subtype-induction framework gives unitary Hessenberg reduction with a
protected boundary column from suitable descent data. A unitary one-step oracle
supplies these data and yields unitary and ordinary Hessenberg reductions for
complex square matrices.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

/-- Data for unitary boundary descent on nonempty indices. Above the base
dimension, a related predecessor admits a slice of strictly smaller dimension.
Solutions lift from that slice and transport back along the relation. -/
structure UnitaryHessenbergBoundaryProofData where
  r_sub :
    PosHessenbergBoundaryUniverse ℂ → PosHessenbergBoundaryUniverse ℂ → Prop
  IsSliceable_sub : PosHessenbergBoundaryUniverse ℂ → Prop
  slice_sub :
    ∀ x_sub : PosHessenbergBoundaryUniverse ℂ,
      IsSliceable_sub x_sub → HessenbergBoundaryUniverse.{u} ℂ
  transport_sub :
    ∀ {x_sub y_sub : PosHessenbergBoundaryUniverse ℂ},
      r_sub y_sub x_sub →
        UnitaryHessenbergBoundary_P (y_sub : HessenbergBoundaryUniverse.{u} ℂ) →
          UnitaryHessenbergBoundary_P (x_sub : HessenbergBoundaryUniverse.{u} ℂ)
  lift_from_slice_sub :
    ∀ (x_sub : PosHessenbergBoundaryUniverse ℂ) (hx : IsSliceable_sub x_sub),
      UnitaryHessenbergBoundary_P (slice_sub x_sub hx) →
        UnitaryHessenbergBoundary_P (x_sub : HessenbergBoundaryUniverse.{u} ℂ)
  reach_sub :
    ∀ x_sub : PosHessenbergBoundaryUniverse ℂ,
      hessenbergBoundaryμ (x_sub : HessenbergBoundaryUniverse.{u} ℂ) >
        hessenbergBoundaryμBase →
        Σ' (y_sub : PosHessenbergBoundaryUniverse ℂ),
          Σ' (hy : IsSliceable_sub y_sub),
            r_sub y_sub x_sub ∧
              hessenbergBoundaryμ (slice_sub y_sub hy) <
                hessenbergBoundaryμ (x_sub : HessenbergBoundaryUniverse.{u} ℂ)

/-- A unitary one-step oracle supplies ready predecessors by unitary similarity.
Slicing a ready predecessor decreases dimension, and solutions lift through the
slice and transport back through the similarity. -/
noncomputable def unitaryHessenbergBoundaryProofDataOfStepOracle
    (oracle : UnitaryHessenbergBoundaryStepOracle.{u}) :
    UnitaryHessenbergBoundaryProofData.{u} where
  r_sub := unitaryHessenbergBoundaryStepRel oracle
  IsSliceable_sub := fun x_sub =>
    HessenbergBoundaryReady (x_sub : HessenbergBoundaryUniverse.{u} ℂ)
  slice_sub := fun x_sub _ => hessenbergBoundarySliceSub x_sub
  transport_sub := by
    intro x_sub y_sub hrel hP
    subst hrel
    exact
      unitaryHessenbergBoundary_transport_unitarySimilarity
        (x_sub : HessenbergBoundaryUniverse.{u} ℂ)
        (oracle.Q x_sub) (oracle.unitary_Q x_sub) hP
  lift_from_slice_sub := by
    intro x_sub hx hP
    exact unitaryHessenbergBoundary_lift_from_ready x_sub hx hP
  reach_sub := by
    intro x_sub hgt
    let y_sub := unitaryHessenbergBoundaryStepObject oracle x_sub
    have hslice : HessenbergBoundaryReady (y_sub : HessenbergBoundaryUniverse.{u} ℂ) := by
      simpa [y_sub, unitaryHessenbergBoundaryStepObject] using oracle.ready x_sub
    have hmono :
        hessenbergBoundaryμ (y_sub : HessenbergBoundaryUniverse.{u} ℂ) ≤
          hessenbergBoundaryμ (x_sub : HessenbergBoundaryUniverse.{u} ℂ) := by
      exact Nat.le_refl (hessenbergBoundaryμ (x_sub : HessenbergBoundaryUniverse.{u} ℂ))
    exact
      ⟨y_sub, hslice, rfl,
        lt_of_lt_of_le (hessenbergBoundarySliceProgress y_sub) hmono⟩

/-- With no nonempty subtype representative or with dimension at most the base
dimension, the index type is empty and the unitary boundary predicate holds
vacuously. -/
private theorem unitaryHessenbergBoundary_base_univ
    (x : HessenbergBoundaryUniverse.{u} ℂ) :
    ((∀ x_sub : PosHessenbergBoundaryUniverse ℂ,
        (x_sub : HessenbergBoundaryUniverse ℂ) ≠ x) ∨
      hessenbergBoundaryμ x ≤ hessenbergBoundaryμBase) →
      UnitaryHessenbergBoundary_P x := by
  intro hx hne
  have hzero : Fintype.card x.ι = 0 :=
    hessenbergBoundaryBaseDimEqZero x hx
  have hEmpty : IsEmpty x.ι := Fintype.card_eq_zero_iff.mp hzero
  obtain ⟨i⟩ := hne
  exact False.elim (@IsEmpty.false _ hEmpty i)

/-- Assemble subtype induction for the unitary boundary predicate from the
predecessor relation, slicing and transport laws, dimension decrease, and
empty-index base case. -/
noncomputable def unitaryHessenbergBoundary_framework_inst
    (proofData : UnitaryHessenbergBoundaryProofData.{u}) :
    SubtypeInductionInstance
      (HessenbergBoundaryUniverse.{u} ℂ)
      (PosHessenbergBoundaryUniverse ℂ)
      (fun x => (x : HessenbergBoundaryUniverse.{u} ℂ)) where
  μ := hessenbergBoundaryμ
  μ_base := hessenbergBoundaryμBase
  P := UnitaryHessenbergBoundary_P
  P_sub := fun x_sub =>
    UnitaryHessenbergBoundary_P (x_sub : HessenbergBoundaryUniverse.{u} ℂ)
  P_compat := by
    intro x_sub
    rfl
  r_sub := proofData.r_sub
  IsSliceable_sub := proofData.IsSliceable_sub
  slice_sub := proofData.slice_sub
  transport_sub := by
    intro x_sub y_sub hrel hP
    exact proofData.transport_sub hrel hP
  lift_from_slice_sub := by
    intro x_sub hx hP
    exact proofData.lift_from_slice_sub x_sub hx hP
  reach_sub := by
    intro x_sub hgt
    exact proofData.reach_sub x_sub hgt
  base_univ := unitaryHessenbergBoundary_base_univ

/-- Given unitary boundary descent data, every boundary object with nonempty
indices admits a unitary Hessenberg reduction whose transformed column vanishes
away from the least index. -/
theorem exists_unitaryHessenbergBoundary_framework
    (proofData : UnitaryHessenbergBoundaryProofData.{u})
    (x : HessenbergBoundaryUniverse.{u} ℂ) :
    UnitaryHessenbergBoundary_P x := by
  let inst :
      SubtypeInductionInstance
        (HessenbergBoundaryUniverse.{u} ℂ)
        (PosHessenbergBoundaryUniverse ℂ)
        (fun x => (x : HessenbergBoundaryUniverse.{u} ℂ)) :=
    unitaryHessenbergBoundary_framework_inst proofData
  exact
    (SubtypeInductionInstance.prove inst) x

/-- Given a unitary boundary-step oracle, every complex square matrix on a
finite linearly ordered index type admits a unitary Hessenberg reduction.
The nonempty case descends with a zero protected column. -/
theorem exists_unitary_hessenberg_reduction
    (oracle : UnitaryHessenbergBoundaryStepOracle.{u})
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) :
    HasUnitaryHessenberg A := by
  by_cases hne : Nonempty ι
  · let x : HessenbergBoundaryUniverse.{u} ℂ :=
      HessenbergBoundaryUniverse.ofMatrixColumn A 0
    have hP : UnitaryHessenbergBoundary_P x :=
      exists_unitaryHessenbergBoundary_framework
        (unitaryHessenbergBoundaryProofDataOfStepOracle oracle) x
    have hBoundary : HasUnitaryHessenbergBoundary A (0 : Matrix ι Unit ℂ) := by
      simpa [x] using hP hne
    exact hasUnitaryHessenberg_of_hasUnitaryHessenbergBoundary hBoundary
  · have hEmpty : IsEmpty ι := not_nonempty_iff.mp hne
    have hSubsingleton : Subsingleton ι :=
      ⟨fun i _ => False.elim (@IsEmpty.false _ hEmpty i)⟩
    exact @base_unitaryHessenberg_subsingleton ι _ _ _ hSubsingleton A

/-- Given a unitary boundary-step oracle, every complex square matrix on a
finite linearly ordered index type admits an ordinary Hessenberg reduction.
The adjoint of the unitary similarity matrix supplies its two-sided inverse. -/
theorem exists_hessenberg_reduction_of_unitary_oracle
    (oracle : UnitaryHessenbergBoundaryStepOracle.{u})
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) :
    HasHessenberg A :=
  hasHessenberg_of_hasUnitaryHessenberg
    (exists_unitary_hessenberg_reduction oracle A)

end MatDecompFormal.Instances
