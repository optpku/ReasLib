/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicStack.MorphismProperty
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Representable.Covering

/-!
# Testing immersions of algebraic stacks on an fppf covering

An immersion, open immersion, or closed immersion of algebraic stacks can be
tested after base change along a surjective, flat, locally finitely presented
morphism from an algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

namespace OpenImmersion

end OpenImmersion

namespace ClosedImmersion

end ClosedImmersion

namespace Immersion

end Immersion

end AlgebraicGeometry.Groupoids.Hom
