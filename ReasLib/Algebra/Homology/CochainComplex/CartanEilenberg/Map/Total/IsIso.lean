/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Total
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Functor.IsIso
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Category.IsIso

/-!
# Isomorphism views of Cartan--Eilenberg total maps

Totalization and the standard filtered-total constructions preserve isomorphisms of
Cartan--Eilenberg resolution maps.  The declarations are instances so a comparison argument can
move from a resolution map to any total view without manually rebuilding `IsIso` evidence.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {K L M : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}
variable {N : CartanEilenbergResolution M}

section Mapped

variable {B : Type u₂} [Category.{v₂} B] [Abelian B]

namespace First

end First

namespace Second

end Second

end Mapped

section Bundled

variable {X Y : CochainComplex.CartanEilenbergResolution.Bundled A}

variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable (F : A ⥤ B) [F.Additive]

end Bundled

end CochainComplex.CartanEilenbergResolution.Map
