/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay
public import ReasLib.RingTheory.LocalProperty
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary
public import ReasLib.RingTheory.Catenary.FiniteType
public import ReasLib.RingTheory.CohenMacaulay.Module.Local
public import ReasLib.Topology.Specialization.Dimension

/-!
# Dimension functions on Cohen–Macaulay schemes

The negative Krull dimension of the local ring defines an integer-valued dimension function on
a Cohen–Macaulay scheme.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.CohenMacaulay

/-- The dimension function of a Cohen–Macaulay scheme is the negative Krull dimension of
the local ring at each point. -/
noncomputable abbrev dimensionFunction (S : Scheme.{u}) [CohenMacaulay S] : S → ℤ :=
  fun s ↦ -(((ringKrullDim (S.presheaf.stalk s)).unbotD 0).toNat : ℤ)

end AlgebraicGeometry.Scheme.CohenMacaulay
