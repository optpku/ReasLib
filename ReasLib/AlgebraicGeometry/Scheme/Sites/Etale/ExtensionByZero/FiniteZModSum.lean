/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Data.ZMod.Basic

/-!
# Finite sums and constant coefficients for étale extension by zero

This module brings the small étale extension-by-zero context together with
finite product constructions and constant sheaves. The coefficient API
provides `ZMod n`, the ring of integers modulo `n`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

universe u

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}}

end CategoryTheory.Sheaf
