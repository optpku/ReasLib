/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Coverage

/-!
# Refinement of presieve sheaf conditions

This leaf contains the topology-independent refinement API for set-valued
presheaves. Fixed-target family bridges belong in
`ReasLib.CategoryTheory.Sites.Family.Sheaf.Refinement`.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.Presieve

variable {C : Type u} [Category.{v} C]

end CategoryTheory.Presieve
