/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.PropertyC
public import ReasLib.CategoryTheory.Sites.AlmostCocontinuous

/-!
# Property (C) and almost cocontinuity for étale sites

This module re-exports property (C) for scheme morphisms, which asks that every small étale
object over the source admit a surjective map over the source from an object pulled back from
the target. It also re-exports the site-theoretic cover-lifting condition that allows an arrow
to land in a sheaf-theoretically empty object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
