/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.AtWorstNodal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AtWorstNodal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalTail
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.ArithmeticGenus
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Genus

/-!
# Semistable morphisms of schemes

A morphism of schemes is semistable when it is at-worst-nodal of relative
dimension one, the unit `𝒪_S ⟶ f_* 𝒪_X` remains an isomorphism after every
base change, and every residue-field fibre has genus at least one and has no
rational tail. Properness is a separate hypothesis; together with
properness, these conditions characterize semistable families of curves.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.Scheme.Hom
open SheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

/-- The residue-field fibre of a scheme morphism, viewed as a scheme over that
residue field. -/
abbrev fibreOverField {X S : Scheme.{u}} (f : X ⟶ S) (s : S) :
    SchemeOverField (S.residueField s) :=
  Over.mk (f.fiberToSpecResidueField s)

namespace IsSemistableFibre

end IsSemistableFibre

end AlgebraicGeometry.SchemeOverField

namespace AlgebraicGeometry

open SchemeOverField

namespace Semistable

end Semistable

end AlgebraicGeometry
