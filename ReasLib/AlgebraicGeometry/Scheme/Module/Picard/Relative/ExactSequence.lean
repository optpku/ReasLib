/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative
public import ReasLib.CategoryTheory.Limits.Shapes.Pullback.Sections

/-!
# Relative Picard and pullback prerequisites

This module re-exports the relative Picard prerequisites for pullback of line bundle
classes, fpqc sheafification, and the monoidal structure on categories over a base.
It also makes categorical pullback and split-epimorphism infrastructure available
for working with sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.RelativePicard

end AlgebraicGeometry.RelativePicard
