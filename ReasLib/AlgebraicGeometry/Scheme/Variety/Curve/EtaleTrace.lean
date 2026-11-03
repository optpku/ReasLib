/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Finiteness.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ConstantZMod
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.WeilTrace

/-!
# Étale cohomological traces on curves

This module defines the alternating trace of cyclic-coefficient étale
cohomology on a smooth projective curve and records its degreewise trace
identities.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AlgebraicCycle AlgebraicGeometry.RelativePicard
open AlgebraicGeometry.AbelianVariety AlgebraicGeometry.Curve
open AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Curve

variable {k : Type u} [Field k] [IsAlgClosed k]

end AlgebraicGeometry.Curve
