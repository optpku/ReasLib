/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.JacobsonSpace
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Derivation.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Vanishing of vector fields over a field

A vector field on a scheme over a field can be viewed as a relative
derivation of its structure sheaf into itself.
`AlgebraicGeometry.Curve.derivationIsZero` expresses vanishing by requiring
the derivation to send every section on every open set to zero.
-/

@[expose] public section

open AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.SchemeOverField
open SheafOfModules
open PresheafOfModules.Derivation'

noncomputable section

universe u

namespace AlgebraicGeometry.Curve

/-- A structure-sheaf derivation is zero when all of its sectionwise additive maps vanish. -/
def derivationIsZero
    {k : Type u} [Field k] (X : SchemeOverField k)
    (D : derivations X.hom.toShHom
      (SheafOfModules.unit X.left.ringCatSheaf : X.left.Modules)) : Prop :=
  let Y := X.left
  let F := Y.presheaf
  ∀ U : (Opens Y)ᵒᵖ, ∀ s : F.obj U, D.d s = 0

end AlgebraicGeometry.Curve
