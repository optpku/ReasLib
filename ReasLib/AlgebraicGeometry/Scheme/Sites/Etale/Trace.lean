/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero

/-!
# Small étale sheaf context for trace maps

This module re-exports the extension by zero context on small étale sites.
It makes available restriction along étale morphisms, site pullback, and
sheafification for presheaves of modules.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme

variable {U X : Scheme.{u}}

end AlgebraicGeometry.Scheme
