/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero.OpenImmersion
public import ReasLib.CategoryTheory.Sites.Point.MorphismOfSites
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/- Lemma 59.70.4 (1): for an open immersion `j : U ⟶ X` and an abelian étale
sheaf `F` on `U`, the adjunction unit `F ⟶ j⁻¹ (j_! F)` is an isomorphism,
where `j_!` is `abelianExtensionByZero` and `j⁻¹` is `etaleRestrictionSheaf`. -/

/- Lemma 59.70.4 (2): for an open immersion `j : U ⟶ X` and an abelian étale
sheaf `F` on `U`, the adjunction counit `j⁻¹ (j_* F) ⟶ F` is an isomorphism,
where `j_*` is the continuous sheaf pushforward of `smallEtalePullback j` and
`j⁻¹` is the matching sheaf pullback. -/

/- Lemma 59.70.4 (3): `j_! F` is unique up to isomorphism among abelian étale
sheaves on `X` whose restriction to `U` is `F` and whose stalks vanish at
geometric points of `X` whose image misses `j.opensRange`; the identification is
the inverse of the canonical comparison `j_! F ⟶ G` adjoint to `F ≅ j⁻¹ G`. -/

/- Lemma 59.70.4 (4): the stalks of `j_! F` vanish at geometric points
whose image is outside `j.opensRange`. -/

end AlgebraicGeometry.Scheme
