/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Immersion
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Definition
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.LocalProperties
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Choice.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Coherence
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf.Naturality
public import ReasLib.CategoryTheory.Sites.LocallyBijective.SheafLift
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Restriction

/-!
# Picard stack of a morphism of schemes

The category of invertible modules on base changes of `f : X ⟶ S`, bundled as a
stack in groupoids over `(Sch/S)_fppf`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

namespace Scheme.Hom

/-- The hypothesis that every base change `f_T : X_T ⟶ T` has
`O_T ⟶ f_{T,*} O_{X_T}` an isomorphism. -/
class IsIsoBaseChangeStructurePushforward {X S : Scheme.{u}} (f : X ⟶ S) : Prop where
  /-- Every base change induces an isomorphism of structure sheaves. -/
  isIso_baseChange :
    ∀ T : Over S, IsIso (pullback.snd f T.hom).commRingSheafPushforwardMap

/-- The structure-sheaf map of a base change is an isomorphism under the named hypothesis. -/
instance instIsIsoCommRingSheafPushforwardMap {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIsoBaseChangeStructurePushforward f] (T : Over S) :
    IsIso (pullback.snd f T.hom).commRingSheafPushforwardMap :=
  IsIsoBaseChangeStructurePushforward.isIso_baseChange T

end Scheme.Hom

namespace Picard

/-- The canonical map `X_T ⟶ X_{T'}` induced by a morphism of test objects over `S`. -/
def baseChangeMap {X S : Scheme.{u}} (f : X ⟶ S) {T T' : Over S} (φ : T ⟶ T') :
    pullback f T.hom ⟶ pullback f T'.hom :=
  pullback.lift (pullback.fst f T.hom) (pullback.snd f T.hom ≫ φ.left)
    (Eq.trans (pullback.condition (f := f) (g := T.hom))
      (Eq.trans (congrArg (fun t => pullback.snd f T.hom ≫ t) φ.w.symm)
        (Category.assoc (pullback.snd f T.hom) φ.left T'.hom).symm))

end Picard

end AlgebraicGeometry
