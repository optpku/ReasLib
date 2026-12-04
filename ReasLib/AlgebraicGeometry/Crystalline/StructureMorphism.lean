/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Site
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.Big
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.AlgebraicGeometry.Crystalline.Functoriality
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous.Sheafification

/-!
# Site imports for the crystalline structure morphism

This module collects the crystalline and big Zariski site imports with the
functoriality of crystalline objects under compatible maps of divided-power
bases. It also exports the sheaf functors induced by cocontinuous functors
of sites and the comparison of cocontinuous pullback with sheafification.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Crystalline

section Compatibilities

variable {p : ℕ} [Fact (Nat.Prime p)] (B B' : Base.{u} p)
variable (f : B.source ⟶ B'.source)
variable (g : DividedPowerSchemeHom B.ideal B'.ideal B.toSpec B'.toSpec)
variable (h_comm : f ≫ B'.sourceToClosed = B.sourceToClosed ≫ g.zeroFiberMap)
variable (h_dividedPowers_compatible :
  ∀ (V : B'.scheme.affineOpens) (W : B.scheme.affineOpens)
    (hVW : W.1 ≤ g.base ⁻¹ᵁ V.1),
    (B'.dividedPowers V).IsDPMorphism (B.dividedPowers W) (g.base.appLE V W hVW).hom)

end Compatibilities

end AlgebraicGeometry.Scheme.Crystalline

end
