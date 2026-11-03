/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Monomorphism
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property

/-!
# Immersions of groupoid fibrations

A 1-morphism of categories fibred in groupoids over `(Sch/S)_fppf` that is
representable by algebraic spaces is an open immersion, a closed immersion, or
an immersion when every representing morphism of algebraic spaces
`fy : Fy ⟶ ofOver U` has the matching algebraic-space immersion property.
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
