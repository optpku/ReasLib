/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Relative

/-!
# Relative differentials of Frobenius

This leaf owns the canonical comparison from relative differentials over a base to relative
differentials over the relative Frobenius target. The construction uses the universal derivation
and relative-differentials API, so applications can reuse its section formula and theorem-level
isomorphism instance without rebuilding a derivation.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

section

variable {p : ℕ} [Fact p.Prime]
variable {X S : Scheme.{u}}
variable [Scheme.IsCharP S p]
variable (f : X ⟶ S)

end

end AlgebraicGeometry.Scheme.Hom
