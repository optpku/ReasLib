/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism.Seminormalization.Affine

/-!
# Localization of affine seminormalizations

This module records compatibility of maximal seminormalization subalgebras with localization.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.UniversalHomeomorphism

variable {A B Aₛ Bₛ : Type u} [CommRing A] [CommRing B] [CommRing Aₛ] [CommRing Bₛ]
variable [Algebra A B] {S : Submonoid A} [Algebra A Aₛ] [IsLocalization S Aₛ]
variable [Algebra B Bₛ] [IsLocalization (Algebra.algebraMapSubmonoid B S) Bₛ]
variable [Algebra Aₛ Bₛ]
variable [Algebra A Bₛ] [IsScalarTower A B Bₛ] [IsScalarTower A Aₛ Bₛ]

end AlgebraicGeometry.UniversalHomeomorphism
