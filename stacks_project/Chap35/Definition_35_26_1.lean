/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.CategoryTheory.MorphismProperty.SiteLocal
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory

/- Definition 35.26.1: For any of the Zariski, fpqc, fppf, étale, smooth, or syntomic
precoverages, a property of morphisms of schemes is local on the source if and only if it
holds for a morphism exactly when it holds after precomposition with every member of each
covering family of its source. -/

