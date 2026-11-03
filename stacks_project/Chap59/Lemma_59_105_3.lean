/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Etale.Gluing
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.IsBlowup.Etale
open CategoryTheory.Sheaf

noncomputable section

universe w u

namespace AlgebraicGeometry.IsBlowup.Etale

variable {X X' : Scheme.{u}}
variable [∀ Z : Scheme.{u}, HasSheafify Z.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ Z : Scheme.{u},
    HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ {A B : Scheme.{u}} (h : A ⟶ B),
    ((smallEtalePullback h).sheafPushforwardContinuous AddCommGrpCat.{u}
      B.smallEtaleTopology A.smallEtaleTopology).IsRightAdjoint]
variable [∀ Z : Scheme.{u},
    HasDerivedCategory.{w} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]

/- Lemma 59.105.3 (1): given a blow-up square of a finite-type quasi-coherent closed
subscheme, torsion objects `K'` in `D⁺(X'_étale)` and `L` in `D⁺(Z_étale)`, and an
isomorphism `γ : K'|_E ≅ L|_E`, there exist `K` in `D⁺(X_étale)` and isomorphisms
`f : K|_{X'} ≅ K'`, `g : K|_Z ≅ L` such that `γ = g|_E ∘ f⁻¹|_E`. -/

/- Lemma 59.105.3 (2): given in addition a torsion object `M` in `D⁺(X_étale)` and
compatible morphisms `α : K' ⟶ M|_{X'}`, `β : L ⟶ M|_Z`, there exists `φ : K ⟶ M` in
`D(X_étale)` with `φ|_{X'} = f.hom ≫ α` and `φ|_Z = g.hom ≫ β`. The published last
arrow `M ⟶ K` with restrictions `a ∘ f` and `b ∘ g` is type-inconsistent (`a ∘ f`
would have type `K|_{X'} ⟶ M|_{X'}`); the proof constructs `K ⟶ M`. -/

end AlgebraicGeometry.IsBlowup.Etale

end

end
