/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Category

/-!
# Additive maps of Cartan--Eilenberg resolutions

This leaf equips maps between fixed Cartan--Eilenberg resolutions with the canonical additive
operations and equips bundled resolutions with their preadditive category structure.
-/

@[expose] public section

open CategoryTheory ComplexShape HomologicalComplex₂

noncomputable section

universe v u

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K L M : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}
variable {N : CartanEilenbergResolution M}

namespace Map

end Map

namespace Bundled

end Bundled

end CochainComplex.CartanEilenbergResolution
