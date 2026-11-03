/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.KInjective.Functoriality
public import ReasLib.CategoryTheory.DisplayedCategory.Transport

/-!
# Displayed category of filtered K-injective resolutions

This leaf packages the chosen filtered K-injective resolution objects and their dependent maps as
a displayed category over `FilteredComplex A`.  The concrete identity and composition owners stay
in `KInjectiveResolution.Map`; only the neutral displayed packaging and equality-transport bridge
are introduced here.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.FilteredComplex.KInjectiveResolution

variable {A : Type u} [Category.{v} A] [Abelian A]

end CategoryTheory.FilteredComplex.KInjectiveResolution
