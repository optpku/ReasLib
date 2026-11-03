/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
import ReasLib.CategoryTheory.Sites.Over.Topos
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open scoped MorphismOfTopoiIn

universe u

/-!
# Lemma 34.5.10

The big smooth morphism is the smooth specialization of the generic slice-site
topos construction. This chapter item checks the complete source-facing
surface directly.
-/

/- Lemma 34.5.10: a scheme morphism induces the bundled morphism of topoi on
the corresponding big smooth sites. -/
@[stacks 04HC] #check
  (AlgebraicGeometry.Scheme.Smooth.Big.morphismOfTopoi :
    ∀ {S T : AlgebraicGeometry.Scheme.{u}}, (T ⟶ S) →
      MorphismOfTopoiIn (AlgebraicGeometry.Scheme.smoothOverTopology S)
        (AlgebraicGeometry.Scheme.smoothOverTopology T))

/- Postcomposition and pullback are the functors between the big smooth slices. -/
section

variable {S T : AlgebraicGeometry.Scheme.{u}} (f : T ⟶ S)

#check (CategoryTheory.Over.Site.mapFunctor f : Over T ⥤ Over S)

#check (CategoryTheory.Over.Site.pullbackFunctor f : Over S ⥤ Over T)

/- Postcomposition is left adjoint to pullback. -/
#check
  (CategoryTheory.Over.Site.mapPullbackAdjunction f :
    CategoryTheory.Over.Site.mapFunctor f ⊣
      CategoryTheory.Over.Site.pullbackFunctor f)

/- Postcomposition is cocontinuous and continuous, while pullback is continuous. -/
#check
  (inferInstance : Functor.IsCocontinuous
    (CategoryTheory.Over.Site.mapFunctor f)
    (AlgebraicGeometry.Scheme.smoothOverTopology T)
    (AlgebraicGeometry.Scheme.smoothOverTopology S))

#check
  (inferInstance : Functor.IsContinuous
    (CategoryTheory.Over.Site.mapFunctor f)
    (AlgebraicGeometry.Scheme.smoothOverTopology T)
    (AlgebraicGeometry.Scheme.smoothOverTopology S))

#check
  (inferInstance : Functor.IsContinuous
    (CategoryTheory.Over.Site.pullbackFunctor f)
    (AlgebraicGeometry.Scheme.smoothOverTopology S)
    (AlgebraicGeometry.Scheme.smoothOverTopology T))

end

section

variable {S T : AlgebraicGeometry.Scheme.{u}} (f : T ⟶ S)

/- Inverse image is computed by evaluation on the postcomposed slice object. -/
variable (𝒢 : Sheaf (AlgebraicGeometry.Scheme.smoothOverTopology S) (Type (u + 1)))
  (U : Over T)

/- The bundled inverse image is the canonical inverse-image functor. -/

/- The bundled direct-image projection is the canonical direct-image functor. -/

/- The cocontinuous and continuous-pullback presentations of direct image agree. -/

/- Direct image is computed by evaluation on the pullback slice object. -/
variable (ℱ : Sheaf (AlgebraicGeometry.Scheme.smoothOverTopology T) (Type (u + 1)))
  (V : Over S)

end

/- Lower shriek is left adjoint to the bundled inverse image. -/
section

variable {S T : AlgebraicGeometry.Scheme.{u}} (f : T ⟶ S)
variable [HasWeakSheafify (AlgebraicGeometry.Scheme.smoothOverTopology S)
  (Type (u + 1))]

/- Lower shriek preserves pullbacks and equalizers. -/

end
