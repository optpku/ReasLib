/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.PushforwardTensor
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# The structure module for relative de Rham duality

For a scheme `S`, `structureModule S` is the structure sheaf on the
coefficient site associated to the identity of `S`, viewed as a module
over itself. It is the tensor unit for modules on that site.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape RingedSite.Hom TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

-- Local instance justification (defeq pin): moduleCat_hasDerivedCategory and SheafOfModules.RingedSite.moduleCategoryHasDerivedCategory align DerivedCategory.singleFunctor, homologyFunctor, and canonical tensor symmetry with the coefficient-site presentation used by DerivedPushforward.derivedComplex and CanonicalTensor.tensor.

namespace AlgebraicGeometry.Scheme.DeRham.PoincareDuality

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The structure sheaf of the identity coefficient site, regarded as a module over itself. -/
noncomputable abbrev structureModule (S : Scheme.{u}) :=
  SheafOfModules.RingedSite.unitModule (Opens.grothendieckTopology S)
    (RingedSpace.DeRham.coefficients (𝟙 S : S ⟶ S).toLRSHom.toShHom)

section UnitAction

end UnitAction

end AlgebraicGeometry.Scheme.DeRham.PoincareDuality

namespace AlgebraicGeometry.Scheme.DeRham

variable {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ)
variable [CompactSpace S] [QuasiSeparatedSpace S] [IsProper f] [Smooth f]
variable [Scheme.Hom.RelativeDimension f n]

end AlgebraicGeometry.Scheme.DeRham
