/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.OverField
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Etale

noncomputable section

universe u

/- Lemma 59.97.6: if `K` is a field, `x : X ⟶ Spec (CommRingCat.of K)` and
`s : S' ⟶ Spec (CommRingCat.of K)` are structure morphisms, the squares
`IsPullback p f' x s` and `IsPullback h e f' g` are cartesian, and
`g : T ⟶ S'` is quasi-compact and quasi-separated, then for every abelian sheaf
`F` on `T.smallEtaleTopology` whose geometric stalks are torsion of orders
invertible in `K`, the derived étale base-change map
`(f')⁻¹ R g_* F ⟶ R h_* e⁻¹ F` is an isomorphism. -/

end

end
