/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Finite sums and étale extension by zero

This module assembles the ingredients for finite sums of sheaves obtained
by extension by zero from constant sheaves on affine étale objects. The
coefficient category consists of modules over a ring, and the small étale
site is assumed to admit weak sheafification with these coefficients.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

universe u w

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}} {Λ : Type w} [Ring Λ]

variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]

end CategoryTheory.Sheaf
