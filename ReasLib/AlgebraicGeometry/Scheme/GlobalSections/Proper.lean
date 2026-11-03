/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Artinian.Module
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections

/-!
# Global sections of proper schemes over fields

This module records finiteness, factorization, and geometric properties of the
global-sections algebra of a proper scheme over a field.
-/

@[expose] public section

open CommRingCat TopologicalSpace

universe u

namespace AlgebraicGeometry

open Scheme.Hom

section

variable {k : Type u} [Field k]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))

namespace Scheme.GlobalSections

end Scheme.GlobalSections

end

end AlgebraicGeometry
