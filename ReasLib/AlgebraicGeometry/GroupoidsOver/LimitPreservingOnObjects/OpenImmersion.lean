/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.LimitPreservingOnObjects
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Immersion

/-!
# Limit preservation on objects and immersions of groupoid fibrations

This module re-exports the interfaces for limit preservation on objects and for
immersions of categories fibred in groupoids over `(Sch/S)_fppf`. For a morphism
representable by algebraic spaces, the immersion interface treats openness,
closedness, and the immersion property through the corresponding properties of
the representing morphisms of algebraic spaces.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

namespace AlgebraicGeometry.Groupoids.Hom.LimitPreservingOnObjects

end AlgebraicGeometry.Groupoids.Hom.LimitPreservingOnObjects
