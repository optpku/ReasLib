/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GScheme
public import ReasLib.AlgebraicGeometry.Scheme.J2
public import ReasLib.AlgebraicGeometry.Scheme.LocalRingProperty.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary
public import ReasLib.RingTheory.Excellent

/-!
# Excellent and quasi-excellent schemes

A scheme is (quasi-)excellent when the corresponding ring property holds on an affine open
neighbourhood of every point. Excellence is equivalent to quasi-excellence together with
universal catenarity.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- A scheme is quasi-excellent if every point admits an affine open neighbourhood whose ring of
sections is a quasi-excellent ring. -/
abbrev QuasiExcellent (X : Scheme.{u}) : Prop :=
  X.HasRingPropertyLocally (fun A : CommRingCat.{u} ↦ IsQuasiExcellentRing.{u, u} A)

/-- A scheme is excellent if every point admits an affine open neighbourhood whose ring of
sections is an excellent ring. -/
abbrev Excellent (X : Scheme.{u}) : Prop :=
  X.HasRingPropertyLocally (fun A : CommRingCat.{u} ↦ IsExcellentRing.{u, u} A)

end AlgebraicGeometry.Scheme
