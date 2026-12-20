/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.BaseChange.Presentation

/-!
# Canonical chain map of completed naive cotangent complexes under pair base change

Scalar extension of `NL_{B1/A1}^∧` along `B1 → (B1 ⊗[A1] A2)^∧`, followed by
the Jacobian/conormal comparison attached to a same-variable presentation of
the completed base change, yields a chain map
`NL_{B1/A1}^∧ ⊗_{B1} B2 ⟶ NL_{B2/A2}^∧`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open Algebra.Extension
open Algebra.NaiveCotangent.Adic
open Algebra.TopologicallyFiniteType
open CommAlgCat.TopologicallyFiniteType (includeLeftToCompletion)

namespace Algebra.NaiveCotangent.Adic

namespace BaseChange

variable {A1 A2 B1 ι : Type u}
variable [CommRing A1] [CommRing A2] [Algebra A1 A2] [CommRing B1] [Algebra A1 B1]

/-- Coordinatewise application of `includeLeftToCompletion`, as a morphism into
the restriction of scalars of `ι → (B1 ⊗[A1] A2)^∧`. -/
def onVars (I2 : Ideal A2) :
    ModuleCat.of B1 (ι → B1) ⟶
      (ModuleCat.restrictScalars
          (algebraMap B1 (completedBaseChange A1 I2 B1))).obj
        (ModuleCat.of (completedBaseChange A1 I2 B1)
          (ι → completedBaseChange A1 I2 B1)) :=
  ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars
      (algebraMap B1 (completedBaseChange A1 I2 B1))).obj
        (ModuleCat.of (completedBaseChange A1 I2 B1)
          (ι → completedBaseChange A1 I2 B1)))
    { toFun := fun dx i => includeLeftToCompletion I2 B1 (dx i)
      map_add' := by
        intro dx dy
        funext i
        exact map_add (includeLeftToCompletion I2 B1) (dx i) (dy i)
      map_smul' := by
        intro b dx
        funext i
        exact map_mul (includeLeftToCompletion I2 B1) b (dx i) }

/-- The scalar extension `NL_{B1/A1}^∧ ⊗_{B1} (B1 ⊗[A1] A2)^∧` of a completed
naive cotangent complex. -/
def scalarExtension (I1 : Ideal A1) (I2 : Ideal A2)
    [Algebra.TopologicallyFiniteType I1 B1] [Fintype ι]
    (P : Presentation A1 B1 I1 ι) :
    ChainComplex (ModuleCat (completedBaseChange A1 I2 B1)) ℕ :=
  ((ModuleCat.extendScalars
        (algebraMap B1 (completedBaseChange A1 I2 B1))).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj
    (naiveCotangent I1 P)

/-- The degree-zero component of the canonical comparison, as the adjunct of
`onVars`. -/
def chainMapZero (I1 : Ideal A1) (I2 : Ideal A2)
    [Algebra.TopologicallyFiniteType I1 B1] [Fintype ι]
    (P : Presentation A1 B1 I1 ι) :
    (scalarExtension I1 I2 P).X 0 ⟶
      ModuleCat.of (completedBaseChange A1 I2 B1)
        (ι → completedBaseChange A1 I2 B1) :=
  ((ModuleCat.extendRestrictScalarsAdj
        (algebraMap B1 (completedBaseChange A1 I2 B1))).homEquiv _ _).symm
    (onVars I2)

variable [IsNoetherianRing A1] [IsNoetherianRing A2]

end BaseChange

end Algebra.NaiveCotangent.Adic
