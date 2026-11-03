/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fppf
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Comparison

/-!
# Comparisons with fpqc covering families

The standard geometric covering families considered here are all fpqc
covering families.
-/

@[expose] public section

open CategoryTheory

universe u v

variable {T : AlgebraicGeometry.Scheme.{u}} {ι : Type v}

