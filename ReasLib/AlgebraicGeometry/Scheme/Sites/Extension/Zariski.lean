/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Conditions

/-!
# Zariski extension of presheaves from scheme subcategories

This leaf states the existence and uniqueness interface for extending a
presheaf on a sufficiently rich full subcategory of `Over S` to a Zariski
sheaf on all schemes over `S` that preserves directed affine limits.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ObjectProperty

universe u

namespace AlgebraicGeometry

namespace Scheme.Over.Extension

end Scheme.Over.Extension

end AlgebraicGeometry
