/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.QCohStack
public import ReasLib.CategoryTheory.Fibered.Stack.Basic
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Quasi-coherent sheaves and fpqc descent

This module combines pairs of an `S`-scheme and a quasi-coherent sheaf with
the site-theoretic framework for stacks of fibered categories. It re-exports
the fpqc topology on schemes and the construction of sites over an object,
which provide the setting for descent over a base scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.QCohStack

end AlgebraicGeometry.QCohStack
