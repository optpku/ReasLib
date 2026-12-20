/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.UnderlyingSheaf
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong.AffineSpace
public import ReasLib.RingTheory.Polynomial.LaurentQuotient
public import ReasLib.Topology.OpenCover.Refinement
public import ReasLib.Topology.Presheaf.Cech.TermIso
public import ReasLib.Topology.Sheaf.Cohomology.Cech.Connecting

/-!
# Čech cohomology of the affine line with doubled origin

This module computes the ordinary Čech cohomology of the structure sheaf on the canonical
two-chart cover and describes the connecting classes of module extensions.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.DoubledOrigin AlgebraicGeometry.RingedSpace
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite SheafOfModules
open TopologicalSpace TopCat.Sheaf.Cohomology.Cech
open scoped AlgebraicGeometry LaurentPolynomial

noncomputable section

universe u

namespace AlgebraicGeometry.DoubledOrigin

variable (k : Type u) [Field k]

/-- The coordinate ring of affine one-space. -/
def chartCoordinateAlgEquiv : coordinateRing k 1 ≃ₐ[k] Polynomial k :=
  MvPolynomial.uniqueAlgEquiv k (ULift.{u} (Fin 1))

private def mixed01 : Fin 2 → ULift.{u} (Fin 2) := ULift.up

private def mixed10 : Fin 2 → ULift.{u} (Fin 2) :=
  fun i ↦ ULift.up (1 - i)

end AlgebraicGeometry.DoubledOrigin

end
