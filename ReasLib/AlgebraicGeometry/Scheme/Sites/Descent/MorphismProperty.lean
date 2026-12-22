/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Standard

/-!
# Descent for properties of scheme morphisms

This module indexes the six standard scheme topologies used in descent and
defines when a property of scheme morphisms has effective descent.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The six scheme topologies used for descent of properties of morphisms. -/
def DescentTopology := Option StandardTopology

end AlgebraicGeometry

namespace AlgebraicGeometry.DescentTopology

/-- The Zariski topology, viewed as a topology for descent. -/
@[match_pattern] def zariski : DescentTopology := some .zariski

/-- The fpqc topology. -/
@[match_pattern] def fpqc : DescentTopology := none

/-- The fppf topology, viewed as a topology for descent. -/
@[match_pattern] def fppf : DescentTopology := some .fppf

/-- The étale topology, viewed as a topology for descent. -/
@[match_pattern] def etale : DescentTopology := some .etale

/-- The smooth topology, viewed as a topology for descent. -/
@[match_pattern] def smooth : DescentTopology := some .smooth

/-- The syntomic topology, viewed as a topology for descent. -/
@[match_pattern] def syntomic : DescentTopology := some .syntomic

/-- The canonical scheme precoverage associated to a descent topology. -/
def precoverage (τ : DescentTopology) : Precoverage Scheme.{u} :=
  match τ with
  | .zariski => Scheme.zariskiPrecoverage
  | .fpqc => Scheme.fpqcPrecoverage
  | .fppf => Scheme.fppfPrecoverage
  | .etale => Scheme.etalePrecoverage
  | .smooth => Scheme.bigSmoothPrecoverage
  | .syntomic => Scheme.bigSyntomicPrecoverage

/-- Embed the five standard topologies into the six descent topologies. -/
def ofStandard : StandardTopology → DescentTopology
  | .zariski => .zariski
  | .etale => .etale
  | .smooth => .smooth
  | .syntomic => .syntomic
  | .fppf => .fppf

end AlgebraicGeometry.DescentTopology

namespace CategoryTheory.MorphismProperty

open AlgebraicGeometry

namespace SatisfiesDescent

end SatisfiesDescent

end CategoryTheory.MorphismProperty
