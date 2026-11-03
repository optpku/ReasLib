/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.RingTheory.AdicCompletion.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Basic
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Basic
public import ReasLib.CategoryTheory.Linear.PrincipalPower.ModuleCat
public import ReasLib.Topology.Sheaves.Abelian.Sheafification

/-!
# Principal completion of cohomology on affine ideal complements

The quotient projections define a canonical comparison from complement cohomology to the
inverse limit of the cohomology of positive principal-power quotients.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.IdealComplement

variable {A : Type u} [CommRing A]

end AlgebraicGeometry.Scheme.Modules.IdealComplement
