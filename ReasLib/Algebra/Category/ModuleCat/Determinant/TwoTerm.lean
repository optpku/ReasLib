/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Determinant.ExteriorPower
public import ReasLib.Algebra.Homology.CochainComplex.Determinant.CanonicalElement
public import ReasLib.Algebra.Homology.CochainComplex.TwoTerm

@[expose] public section

open CategoryTheory
open scoped Module.Determinant

noncomputable section

universe u v

namespace CochainComplex.Determinant

variable {R : Type u} [CommRing R]
variable {N M : ModuleCat.{v} R}

end CochainComplex.Determinant

namespace ModuleCat

variable {R : Type u} [CommRing R]
variable {N M : ModuleCat.{v} R}

end ModuleCat

end
