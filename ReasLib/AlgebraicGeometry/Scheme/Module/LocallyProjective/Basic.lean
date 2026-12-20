/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Locally projective module sheaves on schemes

Local projectivity of a scheme module is modeled by projectivity of its sections over every
affine open.  This is a scheme-specific property: its definition intrinsically refers to affine
open subschemes.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A scheme module is locally projective when its sections over every affine open are
projective modules over the corresponding ring of functions. -/
@[stacks 05JP]
class IsLocallyProjective (ℱ : X.Modules) : Prop where
  /-- Projectivity of the sections over a chosen affine open. -/
  affineOpen_projective (U : X.affineOpens) :
    Module.Projective Γ(X, U) Γ(ℱ, U)

end AlgebraicGeometry.Scheme.Modules
