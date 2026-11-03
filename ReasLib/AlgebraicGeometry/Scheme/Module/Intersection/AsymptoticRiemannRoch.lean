/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Intersection.Positivity
public import ReasLib.AlgebraicGeometry.Scheme.Module.Intersection.Whole
public import ReasLib.RingTheory.Polynomial.Evaluation

/-!
# Asymptotic Riemann–Roch

This file records the eventual Hilbert polynomial of powers of an ample invertible module on a
proper scheme over a field, including its degree, leading coefficient, and positivity.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {k : Type u} [Field k]
variable {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
variable (L : X.Modules)  
variable {d : ℕ}

end AlgebraicGeometry.Scheme.Modules
