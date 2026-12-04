/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule

/-!
# Associated modules in the fpqc setting

This module re-exports the associated-module framework for scheme sites.
For a module on a base scheme and a scheme over that base, the construction
takes global sections of the pulled-back module. These sections form a module
over the ring of global functions on the test scheme.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
