/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints

/-!
# Weakly associated points and quasi-coherent modules

This module re-exports the weakly associated point interface for scheme modules
and the theory of quasi-coherent sheaves of modules. The latter describes
quasi-coherence in terms of local presentations by free sheaves of modules.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (ℱ : X.Modules) [ℱ.IsQuasicoherent]

end AlgebraicGeometry.Scheme.Modules
