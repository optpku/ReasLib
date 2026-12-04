/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ZMod
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Composition of étale pullbacks with residue class coefficients

For sheaves of modules over `ZMod n` on small étale sites,
`zmodSheafPullback_comp` identifies successive inverse images with inverse
image along the composite scheme morphism. The natural isomorphism comes
from the composition isomorphism for pullback on the sites and the
adjunctions between inverse and direct image.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme
open CategoryTheory.Adjunction.Derived
open CategoryTheory.Sheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- Pullback of small-étale `ZMod n`-module sheaves along a composite is the composite pullback. -/
noncomputable def zmodSheafPullback_comp {A B C : Scheme.{u}}
    (p : B ⟶ A) (q : C ⟶ B) (n : ℕ)
    [HasSheafify A.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasSheafify B.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasSheafify C.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [((smallEtalePullback p).sheafPushforwardContinuous (ModuleCat.{u} (ZMod n))
        A.smallEtaleTopology B.smallEtaleTopology).IsRightAdjoint]
    [((smallEtalePullback q).sheafPushforwardContinuous (ModuleCat.{u} (ZMod n))
        B.smallEtaleTopology C.smallEtaleTopology).IsRightAdjoint]
    [((smallEtalePullback (q ≫ p)).sheafPushforwardContinuous (ModuleCat.{u} (ZMod n))
        A.smallEtaleTopology C.smallEtaleTopology).IsRightAdjoint] :
    zmodSheafPullback p n ⋙ zmodSheafPullback q n ≅
      zmodSheafPullback (q ≫ p) n :=
  let siteIso :
      smallEtalePullback p ⋙ smallEtalePullback q ≅ smallEtalePullback (q ≫ p) :=
    (MorphismProperty.Over.pullbackComp q p).symm
  Adjunction.leftAdjointCompIso
    (zmodSheafAdjunction p n) (zmodSheafAdjunction q n)
    (zmodSheafAdjunction (q ≫ p) n)
    (Functor.sheafPushforwardContinuousComp' siteIso (ModuleCat.{u} (ZMod n))
      A.smallEtaleTopology B.smallEtaleTopology C.smallEtaleTopology)

end AlgebraicGeometry.Scheme.Etale

end

end
