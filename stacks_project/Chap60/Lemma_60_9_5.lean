/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Crystalline.OpenRestriction

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Crystalline

universe u

noncomputable section

variable {p : ℕ} [Fact (Nat.Prime p)] (B B' : Base.{u} p)
variable (iX : B'.source ⟶ B.source) [IsOpenImmersion iX]
variable (g : DividedPowerSchemeHom B'.ideal B.ideal B'.toSpec B.toSpec)
variable [IsOpenImmersion g.base]
variable (h_comm : iX ≫ B.sourceToClosed = B'.sourceToClosed ≫ g.zeroFiberMap)
variable (h_dividedPowers :
  ∀ (V : B.scheme.affineOpens) (W : B'.scheme.affineOpens)
    (hVW : W.1 ≤ g.base ⁻¹ᵁ V.1),
    (B.dividedPowers V).IsDPMorphism (B'.dividedPowers W)
      (g.base.appLE V W hVW).hom)

variable [HasSheafify B'.source.smallZariskiTopology (Type (u + 1))]

variable [HasWeakSheafify B.source.smallZariskiTopology (Type (u + 1))]
variable [HasPullbacks (Sheaf B.source.smallZariskiTopology (Type (u + 1)))]
variable [HasBinaryProducts (Sheaf B.source.smallZariskiTopology (Type (u + 1)))]

variable (h_I'_restrict : B'.ideal = B.ideal.comap g.base)

/- Lemma 60.9.5. Compatible open subschemes induce a fully faithful crystalline functor
and the crystalline/Zariski square is a localization square of topoi. -/

end
