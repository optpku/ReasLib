/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.JacobsonSpace
public import ReasLib.AlgebraicGeometry.Scheme.LocalRing.Completion
public import ReasLib.AlgebraicGeometry.Scheme.LocalRingProperty.Basic
public import ReasLib.RingTheory.Regular.GRing

/-!
# G-schemes

A scheme is a G-scheme when the G-ring property holds on an affine open neighbourhood of every
point. This is independent of group actions: a G-scheme in this sense is not a scheme equipped
with an action of a finite group or group scheme.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- A scheme is a G-scheme if every point admits an affine open neighbourhood whose ring of
sections is a G-ring. This terminology is nonstandard: it does not mean a scheme equipped with an
action of a finite group or group scheme. -/
abbrev GScheme (X : Scheme.{u}) : Prop :=
  X.HasRingPropertyLocally (fun A : CommRingCat.{u} ↦ IsGRing A)

end AlgebraicGeometry.Scheme
