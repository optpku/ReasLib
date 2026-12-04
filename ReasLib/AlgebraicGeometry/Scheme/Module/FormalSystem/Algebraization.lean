/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.FormalSystem
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FormalCompletion.ProperSupport
import ReasLib.AlgebraicGeometry.Scheme.Limit.Infinitesimal

/-!
# Formal systems and algebraization of scheme modules

This module re-exports the setting of proper flat formal systems, in which
finitely presented module sheaves with proper support are compatible across
cartesian scheme stages. Algebraization asks for a single module on a scheme
over the limit ring whose restrictions give the prescribed system.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.ProperFlatFormalSystem

end AlgebraicGeometry.Scheme.Modules.ProperFlatFormalSystem
