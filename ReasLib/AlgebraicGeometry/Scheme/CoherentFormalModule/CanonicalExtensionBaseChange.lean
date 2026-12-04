/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.ModuleProRealization
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Pullback

/-!
# Base change for canonical extensions of formal modules

This module gathers the affine base-change setup for studying canonical extensions
of coherent formal modules. The public imports cover the inverse-image open and
pulled-back ideal sheaf, as well as the pro-object realization and stagewise
pullback of formal modules.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable {A' : Type u} [CommRing A'] [Algebra A A'] [Module.Flat A A']

end AlgebraicGeometry.Scheme.CoherentFormalModules
