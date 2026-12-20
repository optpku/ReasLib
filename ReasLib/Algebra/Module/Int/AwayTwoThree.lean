/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The product of the integer localizations away from 2 and 3

Let `S = ℤ[1/2] × ℤ[1/3]`. The structure map `ℤ → S` and the projection onto
its cokernel form a short complex of integer modules. This file defines its
scalar extension to `S` and constructs a retraction of the extended structure
map using multiplication `S ⊗[ℤ] S → S`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TensorProduct

namespace Int

/-- The product of the localizations of `ℤ` away from `2` and `3`. -/
abbrev AwayTwoThree := Localization.Away (2 : ℤ) × Localization.Away (3 : ℤ)

namespace AwayTwoThree

/-- The canonical `ℤ`-module structure induced by the product algebra. -/
instance algebraModule : Module ℤ AwayTwoThree := Algebra.toModule

/-- The quotient of `AwayTwoThree` by the image of its structure map from `ℤ`. -/
abbrev Cokernel := AwayTwoThree ⧸ LinearMap.range (Algebra.linearMap ℤ AwayTwoThree)

/-- The canonical `ℤ`-module structure on the structure-map cokernel. -/
instance cokernelModule : Module ℤ Cokernel :=
  Submodule.Quotient.module (LinearMap.range (Algebra.linearMap ℤ AwayTwoThree))

/-- The short complex formed by the structure map and its range quotient. -/
def shortComplex : ShortComplex (ModuleCat ℤ) :=
  ModuleCat.shortComplexOfCompEqZero (Algebra.linearMap ℤ AwayTwoThree)
    (LinearMap.range (Algebra.linearMap ℤ AwayTwoThree)).mkQ
    (LinearMap.range_mkQ_comp (Algebra.linearMap ℤ AwayTwoThree))

/-- The scalar extension of the structure-map short complex to `AwayTwoThree`. -/
def baseChange : ShortComplex (ModuleCat AwayTwoThree) :=
  shortComplex.map (ModuleCat.extendScalars (algebraMap ℤ AwayTwoThree))

/-- A retraction of the base-changed structure map. -/
def retraction :
    AwayTwoThree ⊗[ℤ] AwayTwoThree →ₗ[AwayTwoThree] AwayTwoThree ⊗[ℤ] ℤ :=
  (TensorProduct.AlgebraTensorModule.rid ℤ AwayTwoThree AwayTwoThree).symm.toLinearMap.comp
    (Algebra.TensorProduct.lmul'' ℤ).toLinearMap

end AwayTwoThree
end Int
