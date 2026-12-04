/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.Data.ZMod.Basic

/-!
# Étale extension by zero with ℤ/nℤ coefficients

This module brings together étale extension by zero and the tools for
changing coefficients from modules over `ZMod n` to their underlying
abelian groups. The coefficient functor acts on presheaves by
postcomposition, giving the comparison setting for torsion sheaves.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Etale.TorsionOnCurve

end AlgebraicGeometry.Etale.TorsionOnCurve
