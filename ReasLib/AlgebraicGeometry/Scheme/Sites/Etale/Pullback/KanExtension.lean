/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback.CommaFinallySmall
public import ReasLib.CategoryTheory.Functor.KanExtension.FinallySmall

/-! # Pointwise left Kan data for small étale pullback

For arbitrary morphisms of schemes and arbitrary presheaves with coefficients
admitting universe-u colimits. The full comma is finally small by the bounded
chart and gluing construction. Stacks' inverse-image colimit formula provides
context; 04D3 concerns representable sheaves and is not the literal statement.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

universe u uA vA

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale
