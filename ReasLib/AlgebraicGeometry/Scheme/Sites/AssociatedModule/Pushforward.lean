/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Functor
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Pullback

/-!
# Pushforward compatibility for associated modules

This module compares pushforward of quasi-coherent modules on schemes with
pushforward of their associated modules on standard sites.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.StandardTopology

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule

variable {S T : Scheme.{u}}

end AlgebraicGeometry.Scheme.AssociatedModule
