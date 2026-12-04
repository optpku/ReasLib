/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Trace
public import ReasLib.AlgebraicGeometry.GroupScheme.AbelianVariety.Trace
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Endomorphism

/-!
# Imports for the Weil trace of curve endomorphisms

This module brings together the cycle-theoretic setup for curve endomorphisms,
the setup for pullback on relative Picard groups, and linear algebraic trace.
On the abelian-variety side it reexports the action of endomorphisms on
rational points and the `ZMod`-module structure on rational torsion.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AlgebraicCycle AlgebraicGeometry.RelativePicard
open AlgebraicGeometry.AbelianVariety AlgebraicGeometry.Curve
open scoped AlgebraicGeometry CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.Curve

variable {k : Type u} [Field k] [IsAlgClosed k]

end AlgebraicGeometry.Curve
