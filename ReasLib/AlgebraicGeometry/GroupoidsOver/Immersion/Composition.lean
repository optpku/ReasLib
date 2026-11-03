/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Immersion

/-!
# Composition of immersions of groupoid fibrations

Immersions, closed immersions, and open immersions of groupoid fibrations over
a scheme are stable under composition.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.Groupoids.Hom

namespace Immersion

end Immersion

namespace ClosedImmersion

end ClosedImmersion

namespace OpenImmersion

end OpenImmersion

end AlgebraicGeometry.Groupoids.Hom
