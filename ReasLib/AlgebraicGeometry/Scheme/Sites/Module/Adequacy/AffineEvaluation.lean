/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.AffineEvaluation.Underlying

/-!
# Affine evaluation for adequate module sheaves

This module brings together adequacy on the standard sites of a scheme and the
underlying functor of affine evaluation. The imports provide the setting for
viewing the values on affine objects as modules over their coordinate rings.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {τ : StandardTopology}

