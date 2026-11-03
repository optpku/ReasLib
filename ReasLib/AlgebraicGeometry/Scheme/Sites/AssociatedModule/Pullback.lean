/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Functor
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Module.Quasicoherent.Pullback

/-!
# Pullback compatibility for associated modules

This module compares pullback of quasi-coherent modules on schemes with pullback
of their associated modules on the standard big and small sites.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.StandardTopology

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule

variable {S T : Scheme.{u}}

end AlgebraicGeometry.Scheme.AssociatedModule
