/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.AffineLocus
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Theorem 58.29.3: if `Y` is an excellent regular scheme over a field, `f : X ⟶ Y`
is of finite type, and `X` is normal, then the inclusion of the maximal open
`V := MorphismProperty.sourceLocus (fun ⦃X Y : Scheme⦄ (g : X ⟶ Y) ↦ Etale g) f ⊂ X`
on which `f` is étale is an affine morphism. -/

