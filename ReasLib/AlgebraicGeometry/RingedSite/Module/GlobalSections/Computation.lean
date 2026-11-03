/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Basic

/-!
# Computation rules for module global sections on ringed sites

These rules expose evaluation, restriction, and functoriality without requiring downstream files
to unfold the compatible-sections submodule used by the global-sections construction.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe z u v w

namespace RingedSite.Hom

namespace ModuleSections

section

variable [UnivLE.{u, w}] [UnivLE.{u, z}]

end

end ModuleSections

end RingedSite.Hom
