/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CompactSupport
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.OpenImmersion

/-!
# Covariance of compactly supported global étale sections along open immersions

For a separated scheme `X` locally of finite type over a field `k` and an abelian
étale sheaf `F`, an open immersion `j : X' ⟶ X` over `k` induces an injective
additive map `H^0_c(X', F|_{X'}) →+ H^0_c(X, F)` by unique extension of properly
supported sections as in `extendSupportedAlongOpen`. These maps assemble into a
covariant functor on Zariski opens of `X`.
-/

public section

open CategoryTheory
open CategoryTheory.Functor
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {k : Type u} [Field k]

/-- The morphism of small étale identity objects `X'_étale ⟶ X_étale` induced by
an open immersion over `k`. -/
def globalEtaleOpenImmersion {X X' : SchemeOverField k} (j : X' ⟶ X)
    [IsOpenImmersion j.left] :
    (etaleRestriction j.left).obj (globalEtale X'.left) ⟶ globalEtale X.left :=
  MorphismProperty.Over.homMk j.left

/-- The underlying scheme morphism of a composite open immersion over `k` is an
open immersion. -/
instance isOpenImmersion_comp_over_left {X X' X'' : SchemeOverField k}
    (j : X' ⟶ X) (j' : X'' ⟶ X')
    [IsOpenImmersion j.left] [IsOpenImmersion j'.left] :
    IsOpenImmersion (j' ≫ j).left :=
  inferInstanceAs (IsOpenImmersion (j'.left ≫ j.left))

end AlgebraicGeometry.Scheme.Etale

end
