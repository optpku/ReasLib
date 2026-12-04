/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.CoverPreserving

/-!
# Associated modules and descent on scheme sites

This module re-exports the associated-module construction, which assigns to a
scheme over the base the global sections of the pulled-back module. It also
re-exports the full subcategory of quasi-coherent modules on a scheme and
the site-theoretic machinery for lifting and preserving covers.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.AssociatedModule

end AlgebraicGeometry.Scheme.AssociatedModule
