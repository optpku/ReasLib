/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Local
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sites.FpqcPrecoverage

/-!
# Open immersions and fpqc precoverage

This module re-exports the framework for local properties of morphisms,
the immersion predicates for algebraic spaces, and their fpqc precoverage.
Open immersions are detected by representability and the open immersion
condition on scheme pullbacks. The fpqc precoverage uses presieves generated
by fpqc covering families.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsOpenImmersion

end AlgebraicGeometry.AlgebraicSpace.IsOpenImmersion
