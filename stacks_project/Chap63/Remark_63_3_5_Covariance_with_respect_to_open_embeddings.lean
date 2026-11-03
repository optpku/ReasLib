/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.OpenImmersion
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale

universe u

/- Remark 63.3.5 (Covariance with respect to open embeddings) (1): if
`f : X ⟶ Y` is separated and locally of finite type, `F` is an abelian sheaf
on `X_étale`, and `j : X' ⟶ X` is an open immersion, there is a canonical
map `etaleLowerShriekOpenImmersion j f : f'_!(F|_{X'}) ⟶ f_! F`. -/

/- Remark 63.3.5 (Covariance with respect to open embeddings) (2): the
canonical comparison `f'_!(F|_{X'}) ⟶ f_! F` is injective. -/

/- Remark 63.3.5 (Covariance with respect to open embeddings) (3): the
comparison fills the triangle with the compact-support inclusions
`etaleLowerShriekι` and the restriction of ordinary pushforwards
`etaleAbelianPushforwardRestrict`. -/

/- Remark 63.3.5 (Covariance with respect to open embeddings) (4): for nested
open immersions `X'' ⟶ X' ⟶ X`, the composite of the two covariance maps is
the covariance map of the composite open immersion. -/

end
