/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.BaseChange.IsomorphismFunctor
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Sheaf

/-!
# Sheaf conditions for base-change properties of module morphisms

This module records fpqc descent for subterminal functors detecting properties
of base-changed morphisms of quasicoherent scheme modules.
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S)
variable {ℱ 𝒢 : X.Modules} [ℱ.IsQuasicoherent] [𝒢.IsQuasicoherent]

end AlgebraicGeometry.Scheme.Modules
