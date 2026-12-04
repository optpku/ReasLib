/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.Birational
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Ingredients for nonsingular projective curve models

This module re-exports curves over a field, regular schemes, and presentations
of projective morphisms by closed immersions into projective bundles. It also
re-exports birationality over a field, which relates varieties through open
subschemes and their function fields.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.NonsingularProjectiveModel

universe u

namespace WithIso

end WithIso

end AlgebraicGeometry.NonsingularProjectiveModel
