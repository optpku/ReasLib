/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Conormal sheaves and modules on affine schemes

This module re-exports the conormal sheaf of a closed immersion, its comparison
with the cotangent sheaf of the kernel ideal, and the tilde construction sending
a module over a commutative ring to a quasi-coherent sheaf on its spectrum.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.Scheme.Hom.Conormal

variable {R : Type u} [CommRing R] (I : Ideal R)

end AlgebraicGeometry.Scheme.Hom.Conormal
