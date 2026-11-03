/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.NumberTheory.Automorphic.GaloisRepresentation

/-!
# Galois representations attached to unramified GL₂ eigenforms

The source-facing bridge for the Drinfeld existence theorem.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
open CategoryTheory Matrix TopologicalSpace
universe u
namespace AlgebraicGeometry.SchemeOverField
variable {k : Type u} [Field k]
variable {ℓ : ℕ} [Fact ℓ.Prime]
variable (X : SchemeOverField k)
variable (xbar : GeometricPoint X.left)

/- Theorem 64.31.2. -/

end AlgebraicGeometry.SchemeOverField
