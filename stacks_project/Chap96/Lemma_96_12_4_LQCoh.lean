/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.LocallyQuasiCoherent

/-!
# Locally quasi-coherent étale module presentations

Compatibility checks for the canonical small-étale definition and its
comparison with the underlying module-presheaf presentation.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver
open SheafOfModules.RingedSite (ringedSiteModuleCategory)

universe u

variable {S : Scheme.{u}}

