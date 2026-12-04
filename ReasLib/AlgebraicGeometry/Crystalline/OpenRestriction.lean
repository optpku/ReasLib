/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Functoriality
public import ReasLib.AlgebraicGeometry.Crystalline.ZariskiComparison
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.SmallToBig
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable

/-!
# Imports for open restriction of crystalline sites

This module brings together morphisms of divided-power setups, crystalline
and Zariski comparison imports, and the tools for restriction along open
immersions. The categorical imports restrict functors to full subcategories
and sheafify representable presheaves. The Zariski imports relate the small
and big topoi.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Crystalline

section Raw

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {S S' X X' : Scheme.{u}}
variable (iX : X' ⟶ X) [hiX : IsOpenImmersion iX]

variable (I : S.IdealSheafData) (I' : S'.IdealSheafData)
variable (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
variable (γ' : ∀ V : S'.affineOpens, DividedPowers (I'.ideal V))
variable (h_compatible :
  ∀ (V : S.affineOpens) (g : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen g))
      (S.presheaf.map (homOfLE (S.basicOpen_le g)).op).hom)
variable (h'_compatible :
  ∀ (V : S'.affineOpens) (g : Γ(S', V)),
    (γ' V).IsDPMorphism (γ' (S'.affineBasicOpen g))
      (S'.presheaf.map (homOfLE (S'.basicOpen_le g)).op).hom)
variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (s' : S' ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (x₀ : X ⟶ I.subscheme) (x₀' : X' ⟶ I'.subscheme)
variable (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))
variable (h_p' : ∀ U : X'.affineOpens, IsNilpotent (p : Γ(X', U)))

variable (base : S' ⟶ S)
variable (zeroFiberMap : I'.subscheme ⟶ I.subscheme)
variable (zeroFiber_comm : zeroFiberMap ≫ I.subschemeι = I'.subschemeι ≫ base)
variable (base_over : base ≫ s = s')
variable (ideal_compatible : I.comap base ≤ I')
variable (h_comm : iX ≫ x₀ = x₀' ≫ zeroFiberMap)
variable (h_dividedPowers :
  ∀ (V : S.affineOpens) (W : S'.affineOpens)
    (hVW : W.1 ≤ base ⁻¹ᵁ V.1),
    (γ V).IsDPMorphism (γ' W) (base.appLE V W hVW).hom)

variable [hbase : IsOpenImmersion base]

end Raw

section Bases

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

end Bases

end AlgebraicGeometry.Scheme.Crystalline
