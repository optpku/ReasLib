/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion.Implications
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion.Section
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank

/-!
# Tools for rational points on schemes over a field

A rational point of a scheme over a field is a section of its structure
morphism. This module re-exports schemes over a field and the tools for studying
such sections, including finite presentation, regularity conditions on
immersions, conormal sheaves, and ranks of finite locally free modules.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField.RationalPoint

end AlgebraicGeometry.SchemeOverField.RationalPoint

end
