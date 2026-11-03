/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Modules.Tilde

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.Scheme.Hom.Conormal

variable {R : Type u} [CommRing R] (I : Ideal R)

end AlgebraicGeometry.Scheme.Hom.Conormal
