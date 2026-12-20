/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialOperator
public import ReasLib.AlgebraicGeometry.RingedSpace.Definition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent

/-!
# Finite-order differential operators between quasicoherent modules

For a scheme morphism `X ⟶ S`, quasicoherent modules on `X` form an additive category whose
morphisms are differential operators of arbitrary finite order relative to `S`.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

/-- Quasicoherent modules on `X`, regarded as objects of the category with finite-order
differential operators relative to `a : X ⟶ S`. -/
def FiniteOrderDifferentialOperatorCat (a : X ⟶ S) : Type (u + 1) := Scheme.QCoh X

namespace FiniteOrderDifferentialOperatorCat

variable (a : X ⟶ S)

/-- The equivalence between objects of the finite-order category and quasicoherent modules. -/
def qcohEquiv : FiniteOrderDifferentialOperatorCat a ≃ Scheme.QCoh X := Equiv.refl _

attribute [irreducible] FiniteOrderDifferentialOperatorCat

/-- Regard a quasicoherent module as an object of the finite-order category. -/
def ofQCoh (F : Scheme.QCoh X) : FiniteOrderDifferentialOperatorCat a :=
  (qcohEquiv a).symm F

/-- The quasicoherent module represented by an object of the finite-order category. -/
def asQCoh (F : FiniteOrderDifferentialOperatorCat a) : Scheme.QCoh X :=
  qcohEquiv a F

/-- Passing a quasicoherent module into the finite-order category and back recovers it. -/
@[simp]
theorem asQCoh_ofQCoh (F : Scheme.QCoh X) : asQCoh a (ofQCoh a F) = F :=
  (qcohEquiv a).apply_symm_apply F

/-- The module sheaf underlying an object of the finite-order category. -/
abbrev underlying (F : FiniteOrderDifferentialOperatorCat a) : X.Modules :=
  Scheme.QCoh.inclusion X |>.obj (asQCoh a F)

/-- The module underlying an object constructed from a quasicoherent module is its object. -/
@[simp]
theorem underlying_ofQCoh (F : Scheme.QCoh X) : underlying a (ofQCoh a F) = F.obj := by
  change (asQCoh a (ofQCoh a F)).obj = F.obj
  rw [asQCoh_ofQCoh]

/-- The coefficient-sheaf morphism defining differential operators relative to `a`. -/
abbrev coefficientMap :=
  RingedSpace.Hom.inverseImageStructureSheafHomComm a.toShHom

end FiniteOrderDifferentialOperatorCat

end AlgebraicGeometry.Scheme.Hom
