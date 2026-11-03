/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward
public import ReasLib.CategoryTheory.Sites.GlobalSections.Naturality

/-!
# Naturality of module global sections on ringed sites

This module specializes the direct-image naturality of sheaf global sections to module sheaves on
arbitrary ringed sites.
-/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe z uX vX uY vY w

namespace RingedSite.Hom

namespace ModuleSections

end ModuleSections

section ModuleValued

namespace ModuleSections

variable [UnivLE.{uX, w}] [UnivLE.{uY, w}]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable [UnivLE.{max uY vX, w}]
variable [UnivLE.{uX, z}] [UnivLE.{uY, z}]

end ModuleSections

end ModuleValued

end RingedSite.Hom
