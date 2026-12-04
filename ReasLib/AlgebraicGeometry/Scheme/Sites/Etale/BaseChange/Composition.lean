/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Injective

/-!
# Étale base change and injective resolutions

This module re-exports the étale base-change interface from `BaseChange.Injective`.
The exports include inverse image, direct image, and the underived base-change map for
abelian sheaves on small étale sites, together with sheaf constructions for ℓ-torsion and
for forgetting module coefficients.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}}
variable [∀ W : Scheme.{u}, HasSheafify W.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ W : Scheme.{u},
    HasInjectiveResolutions (Sheaf W.smallEtaleTopology AddCommGrpCat.{u})]

end AlgebraicGeometry.Scheme.Hom

end
