/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic

/-!
# Sites for source-local morphism properties

This module reexports the étale, smooth, and syntomic sites of schemes together with
the fpqc site. It collects the corresponding covering-family APIs for use with
source-local properties of morphisms.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

