/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.DividedPower
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.LinearAlgebra.ExteriorPower.LeftTensor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# The degree-one divided-power de Rham differential

The ordinary relative differential descends through the divided-power relation quotient
with values in its second exterior-power sheaf. The resulting differential is linear over
the inverse-image base structure sheaf and satisfies the relative Leibniz rule.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation

universe u

noncomputable section

namespace DividedPowerScheme.RelativeDifferentials

variable (T : DividedPowerScheme.{u}) (S : Scheme.{u}) (f : T.scheme ⟶ S)

/-- Restriction to the inverse-image base structure sheaf. -/
abbrev coefficientRestriction :=
  restrictionAlong.{u, u, u, u} (RingedSpace.Hom.inverseImageStructureSheafHomComm f.toShHom)

end DividedPowerScheme.RelativeDifferentials
