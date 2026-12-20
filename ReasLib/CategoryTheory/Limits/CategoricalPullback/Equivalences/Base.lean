/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.EqToHom
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Equivalences.QuasiInverse
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Diagonal.Basic

/-!
# Common-base transport of categorical pullbacks

Change of the common cospan base, its explicit inverse along an equivalence, and projection
comparison APIs.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback
open scoped CategoricalPullback

namespace CategoryTheory
namespace Limits.CategoricalPullback

section CategoricalPullbackEquivalencesImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! ### Equivalence-invariance of the categorical pullback `⊡`

Mathlib lists "Full equivalence-invariance of the notion (follows from suitable 2-functoriality)"
of `CategoricalPullback` as a TODO. The congruences below give useful concrete cases: invariance
under postcomposing both legs with an equivalence of the common base, under natural isomorphisms
of the two legs, and under equivalences of the endpoint domains. They are stated directly for the
explicit `(a, b, F a ≅ G b)` model. -/

section CatPullbackCongr

variable {A₀ B₀ D₀ : Type*} [Category A₀] [Category B₀] [Category D₀]

/-- The inverse cospan transformation to common base change along an equivalence. Its two square
isomorphisms are obtained from the unit of the base equivalence. -/
def BaseChange.inverseTransform
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    CatCospanTransform (F ⋙ eB.functor) (G ⋙ eB.functor) F G :=
  CatCospanTransform.ofIso
    (Functor.associator F eB.functor eB.inverse ≪≫
      Functor.isoWhiskerLeft F eB.unitIso.symm ≪≫
        Functor.rightUnitor F ≪≫ (Functor.leftUnitor F).symm)
    (Functor.associator G eB.functor eB.inverse ≪≫
      Functor.isoWhiskerLeft G eB.unitIso.symm ≪≫
        Functor.rightUnitor G ≪≫ (Functor.leftUnitor G).symm)

/-- The explicit inverse to common base change along an equivalence. -/
noncomputable def BaseChange.inverse
    (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    {D₀' : Type*} [Category D₀'] (eB : D₀ ≌ D₀') :
    (F ⋙ eB.functor) ⊡ (G ⋙ eB.functor) ⥤ F ⊡ G :=
  CategoricalPullback.map (BaseChange.inverseTransform F G eB)

end CatPullbackCongr

end CategoricalPullbackEquivalencesImplementation
end Limits.CategoricalPullback

end CategoryTheory
