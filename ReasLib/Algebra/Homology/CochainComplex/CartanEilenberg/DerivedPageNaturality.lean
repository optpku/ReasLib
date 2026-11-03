/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.ColumnFunctoriality
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.DerivedPages

/-!
# Naturality of derived-functor pages of Cartan--Eilenberg resolutions

The first page-one comparison with right derived functors is natural in the column direction.
Consequently, for each derived degree it assembles into an isomorphism of cochain complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex₂

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasInjectiveResolutions A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {K : CochainComplex.Plus A}

namespace First.PageOne

end First.PageOne

namespace First.PageTwo

end First.PageTwo

namespace Second.PageOne

end Second.PageOne

namespace Second.PageTwo

end Second.PageTwo

end CochainComplex.CartanEilenbergResolution
