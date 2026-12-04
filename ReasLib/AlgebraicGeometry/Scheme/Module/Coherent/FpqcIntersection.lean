/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc.Criteria
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteType.Descent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward

/-!
# Imports for coherent submodules along fpqc morphisms

This module reexports fpqc criteria, descent of finite type, and
quasi-coherence for pullbacks and pushforwards. The setting is a coherent
submodule of the pullback of a quasi-coherent module along a quasi-separated
fpqc morphism of locally Noetherian schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : Y ⟶ X)
variable [QuasiCompact f] [QuasiSeparated f] [Flat f] [Surjective f]
variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
variable (F : X.Modules) [F.IsQuasicoherent]
variable (G : Y.Modules) [G.IsCoherent]
variable (φ : G ⟶ (Scheme.Modules.pullback f).obj F) [Mono φ]

end AlgebraicGeometry.Scheme.Modules
