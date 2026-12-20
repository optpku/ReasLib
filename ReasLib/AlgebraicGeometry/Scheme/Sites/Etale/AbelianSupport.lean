/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SectionSupport

/-!
# Supports of abelian sheaves on the small étale site

The geometric stalk of an abelian sheaf is the additive group obtained by taking its fiber at a
geometric point. The support of the sheaf consists of the underlying scheme points for which
some geometric point above them has nonzero stalk.

For a section over an étale scheme over the base, the supremum of the Zariski opens on which
it vanishes gives its largest vanishing open. The support of the section is the closed
complement of that open.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

@[expose] public section

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale

variable {S : Scheme.{u}}

/-- The additive-group object obtained by taking the small-étale presheaf fiber of an
abelian sheaf at a geometric point of `S`. -/
noncomputable def geometricStalk
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    (sbar : Scheme.GeometricPoint S) : AddCommGrpCat.{u} :=
  (@Scheme.pointSmallEtale S sbar.K inferInstance
    (@IsSepClosed.of_isAlgClosed sbar.K inferInstance sbar.isAlgClosed) sbar.hom).presheafFiber.obj F.1

/-- The support of an abelian sheaf on the small étale site, as the points admitting a
geometric point with nonzero geometric stalk. -/
noncomputable def abelianSheafSupport
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) : Set S :=
  {s | ∃ sbar : Scheme.GeometricPoint S,
    sbar.image = s ∧ ¬ IsZero (geometricStalk F sbar)}

/-- The canonical largest Zariski open on which an étale section vanishes, represented as the
supremum of all vanishing opens. -/
noncomputable def largestVanishingOpen
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (U : S.Etale)
    (σ : F.1.obj (op U)) : U.left.Opens :=
  sSup {W : U.left.Opens | vanishesOn F U σ W}

/-- The support of an étale section, as the bundled closed complement of its largest vanishing
open. -/
noncomputable def abelianSheafSectionSupport
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (U : S.Etale)
    (σ : F.1.obj (op U)) : TopologicalSpace.Closeds U.left :=
  TopologicalSpace.Opens.compl (largestVanishingOpen F U σ)

end AlgebraicGeometry.Scheme.Etale

end
