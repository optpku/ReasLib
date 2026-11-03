/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import ReasLib.Algebra.Category.ModuleCat.Topology.Limit
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.IdealPower.Quotient

/-!
# Formal functions for coherent sheaf cohomology

The canonical comparisons from adic quotients of cohomology to cohomology of
ideal-power quotient sheaves induce a comparison on inverse limits. For a
proper scheme over a Noetherian affine base and a coherent sheaf, this map is
an isomorphism and a homeomorphism for the limit topologies.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ConcreteCategory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.IdealPowerCohomology.Quotient

variable {A : Type u} [CommRing A]
variable {X : Scheme.{u}}
variable [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]

end AlgebraicGeometry.Scheme.Hom.IdealPowerCohomology.Quotient
