/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Sites.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Sheafification
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Admissible

/-!
# Graph comparison from étale extension by zero to finite-support lower shriek

The canonical presheaf map `j_{p!} ⟶ f_{p!}` along an étale morphism, induced
by sending a section on `W : U.Etale` to the finite-support term of its graph
in `U ×_X W`, then left Kan extending and sheafifying.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open FiniteSupport

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]

/-- The graph of `W.hom : W.left ⟶ U` as a morphism into the base change
`U ×_X W`. -/
def graphHom (W : U.Etale) :
    W.left ⟶ baseChangeScheme j ((etaleRestriction j).obj W) :=
  pullback.lift (𝟙 W.left) W.hom

/-- The first projection of the graph is the identity on `W`. -/
theorem graphHom_fst (W : U.Etale) :
    graphHom j W ≫ pullback.fst ((etaleRestriction j).obj W).hom j = 𝟙 W.left :=
  pullback.lift_fst _ _ _

/-- The second projection of the graph recovers `W.hom`. -/
theorem graphHom_snd (W : U.Etale) :
    graphHom j W ≫ pullback.snd ((etaleRestriction j).obj W).hom j = W.hom :=
  pullback.lift_snd _ _ _

variable [LocallyQuasiFinite j]

variable
    [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (etaleRestriction j).op.HasLeftKanExtension F]

variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]

end AlgebraicGeometry.Scheme.Etale

end
