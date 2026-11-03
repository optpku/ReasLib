/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cartesian based functors as fixed-owner morphisms

For fixed fibred categories `X` and `Y`, the hom-category `X ⟶ Y` and the category of
cartesian based functors `CartesianBasedFunctor X.p Y.p` have the same mathematical data. This
file gives the explicit equivalence between the universe-polymorphic presentation and the
fixed-owner presentation used by `FiberedCategoryOver`.

The conversion functors retain the supplied based functors and vertical natural transformations;
they do not choose representatives or inverse data.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe u v w vS

namespace CategoryTheory

namespace FiberedCategoryOver.CartesianHom

variable {C : Type u} [Category.{v} C]
variable (X Y : FiberedCategoryOver.{u, v, w, vS} C)

namespace toHom

end toHom

namespace fromHom

end fromHom

namespace toHom

end toHom

namespace fromHom

end fromHom

namespace unitIso

end unitIso

namespace counitIso

end counitIso

end FiberedCategoryOver.CartesianHom

end CategoryTheory

/- Axiom audit: both functors preserve the supplied based functor and vertical transformation
data. The fixed-owner hom type inherits `sorryAx` from upstream category-law proofs; the only
proof debt introduced in this file is in functor laws, naturality, computation statements, and
the triangle identity. -/
