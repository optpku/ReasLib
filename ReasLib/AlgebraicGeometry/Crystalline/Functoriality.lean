/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Base
public import ReasLib.AlgebraicGeometry.Crystalline.Object
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Covering
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous

/-!
# Base morphisms for crystalline functoriality

`DividedPowerSchemeHom` records a map of schemes over the spectrum of the
integers localized at a prime, a compatible map of closed fibres, and inclusion
of the pulled-back target ideal in the source ideal. The module also sets out
the conditions used for crystalline functoriality, including preservation of
divided powers on the relevant affine sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

/- The base map records the scheme, closed-fibre, and ideal data used by the
   objectwise crystalline construction. -/
/-- A morphism of the divided-power setup over `Spec (ℤ_(p))`, with its map on
the closed fibres and the canonical ideal inclusion. -/
structure DividedPowerSchemeHom {p : ℕ} [Fact (Nat.Prime p)]
    {S S' : Scheme.{u}} (I : S.IdealSheafData) (I' : S'.IdealSheafData)
    (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
    (s' : S' ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p)))) where
  /-- The underlying morphism of schemes. -/
  base : S ⟶ S'
  /-- The induced morphism of the closed fibres. -/
  zeroFiberMap : I.subscheme ⟶ I'.subscheme
  /-- Compatibility with the closed-fibre immersions. -/
  zeroFiber_comm : zeroFiberMap ≫ I'.subschemeι = I.subschemeι ≫ base
  /-- Compatibility of the structure morphisms to `Spec (ℤ_(p))`. -/
  base_over : base ≫ s' = s
  /-- Pullback of the target divided-power ideal is contained in the source ideal. -/
  ideal_compatible : I'.comap base ≤ I

namespace DividedPowerSchemeHom

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {S S' : Scheme.{u}} {I : S.IdealSheafData} {I' : S'.IdealSheafData}
variable {s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p)))}
variable {s' : S' ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p)))}

/-- Construct a setup morphism from its explicit maps and compatibility laws. -/
def of (base : S ⟶ S') (zeroFiberMap : I.subscheme ⟶ I'.subscheme)
    (zeroFiber_comm : zeroFiberMap ≫ I'.subschemeι = I.subschemeι ≫ base)
    (base_over : base ≫ s' = s) (ideal_compatible : I'.comap base ≤ I) :
    DividedPowerSchemeHom I I' s s' where
  base := base
  zeroFiberMap := zeroFiberMap
  zeroFiber_comm := zeroFiber_comm
  base_over := base_over
  ideal_compatible := ideal_compatible

/-- The setup morphism exposes its ideal compatibility condition. -/
theorem ideal_compatible_spec (g : DividedPowerSchemeHom I I' s s') :
    I'.comap g.base ≤ I := g.ideal_compatible

/-- The setup morphism exposes its closed-fibre, base, and ideal compatibility conditions. -/
theorem spec (g : DividedPowerSchemeHom I I' s s') :
    (g.zeroFiberMap ≫ I'.subschemeι = I.subschemeι ≫ g.base ∧
      g.base ≫ s' = s) ∧ I'.comap g.base ≤ I :=
  ⟨⟨g.zeroFiber_comm, g.base_over⟩, g.ideal_compatible⟩

end DividedPowerSchemeHom

namespace Scheme.Crystalline

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {S S' : Scheme.{u}} {I : S.IdealSheafData} {I' : S'.IdealSheafData}
variable {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
variable {γ' : ∀ V : S'.affineOpens, DividedPowers (I'.ideal V)}
variable {h_compatible :
  ∀ (V : S.affineOpens) (f : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
      (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
variable {h'_compatible :
  ∀ (V : S'.affineOpens) (f : Γ(S', V)),
    (γ' V).IsDPMorphism (γ' (S'.affineBasicOpen f))
      (S'.presheaf.map (homOfLE (S'.basicOpen_le f)).op).hom}
variable {X Y : Scheme.{u}} {x₀ : X ⟶ I.subscheme} {y₀ : Y ⟶ I'.subscheme}

variable (f : X ⟶ Y) (base : S ⟶ S')
variable (zeroFiberMap : I.subscheme ⟶ I'.subscheme)
variable (zeroFiber_comm : zeroFiberMap ≫ I'.subschemeι = I.subschemeι ≫ base)
variable (h_comm : f ≫ y₀ = x₀ ≫ zeroFiberMap)

variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (s' : S' ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (base_over : base ≫ s' = s) (ideal_compatible : I'.comap base ≤ I)
variable (pX : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))
variable (pY : ∀ U : Y.affineOpens, IsNilpotent (p : Γ(Y, U)))

variable (dividedPowers_compatible :
  ∀ (V : S'.affineOpens) (W : S.affineOpens)
    (hVW : W.1 ≤ base ⁻¹ᵁ V.1),
    (γ' V).IsDPMorphism (γ W) (base.appLE V W hVW).hom)

end Scheme.Crystalline

section Functoriality

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {S S' : Scheme.{u}} (I : S.IdealSheafData) (I' : S'.IdealSheafData)
variable (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
variable (γ' : ∀ V : S'.affineOpens, DividedPowers (I'.ideal V))
variable (h_compatible :
  ∀ (V : S.affineOpens) (f : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
      (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
variable (h'_compatible :
  ∀ (V : S'.affineOpens) (f : Γ(S', V)),
    (γ' V).IsDPMorphism (γ' (S'.affineBasicOpen f))
      (S'.presheaf.map (homOfLE (S'.basicOpen_le f)).op).hom)
variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (s' : S' ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable {X Y : Scheme.{u}} (x₀ : X ⟶ I.subscheme) (y₀ : Y ⟶ I'.subscheme)
variable (f : X ⟶ Y)
variable (g : DividedPowerSchemeHom I I' s s')
variable (h_comm : f ≫ y₀ = x₀ ≫ g.zeroFiberMap)

namespace CrystallineFunctor

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {S S' : Scheme.{u}} {I : S.IdealSheafData} {I' : S'.IdealSheafData}
variable {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
variable {γ' : ∀ V : S'.affineOpens, DividedPowers (I'.ideal V)}
variable {h_compatible :
  ∀ (V : S.affineOpens) (f : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
      (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
variable {h'_compatible :
  ∀ (V : S'.affineOpens) (f : Γ(S', V)),
    (γ' V).IsDPMorphism (γ' (S'.affineBasicOpen f))
      (S'.presheaf.map (homOfLE (S'.basicOpen_le f)).op).hom}
variable {s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p)))}
variable {s' : S' ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p)))}
variable {X Y : Scheme.{u}} {x₀ : X ⟶ I.subscheme} {y₀ : Y ⟶ I'.subscheme}
variable {f : X ⟶ Y} {g : DividedPowerSchemeHom I I' s s'}
variable {h_comm : f ≫ y₀ = x₀ ≫ g.zeroFiberMap}

end CrystallineFunctor

end Functoriality

section Functoriality

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {S S' : Scheme.{u}} (I : S.IdealSheafData) (I' : S'.IdealSheafData)
variable (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
variable (γ' : ∀ V : S'.affineOpens, DividedPowers (I'.ideal V))
variable (h_compatible :
  ∀ (V : S.affineOpens) (f : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
      (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
variable (h'_compatible :
  ∀ (V : S'.affineOpens) (f : Γ(S', V)),
    (γ' V).IsDPMorphism (γ' (S'.affineBasicOpen f))
      (S'.presheaf.map (homOfLE (S'.basicOpen_le f)).op).hom)
variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (s' : S' ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable {X Y : Scheme.{u}} (x₀ : X ⟶ I.subscheme) (y₀ : Y ⟶ I'.subscheme)
variable (f : X ⟶ Y)
variable (g : DividedPowerSchemeHom I I' s s')
variable (h_comm : f ≫ y₀ = x₀ ≫ g.zeroFiberMap)
variable (h_dividedPowers_compatible :
  ∀ (V : S'.affineOpens) (W : S.affineOpens)
    (hVW : W.1 ≤ g.base ⁻¹ᵁ V.1),
    (γ' V).IsDPMorphism (γ W) (g.base.appLE V W hVW).hom)

end Functoriality

namespace Scheme.Crystalline

variable {p : ℕ} [Fact (Nat.Prime p)] (B B' : Base.{u} p)
variable (f : B.source ⟶ B'.source)
variable (g : DividedPowerSchemeHom B.ideal B'.ideal B.toSpec B'.toSpec)
variable (h_comm : f ≫ B'.sourceToClosed = B.sourceToClosed ≫ g.zeroFiberMap)
variable (h_dividedPowers_compatible :
  ∀ (V : B'.scheme.affineOpens) (W : B.scheme.affineOpens)
    (hVW : W.1 ≤ g.base ⁻¹ᵁ V.1),
    (B'.dividedPowers V).IsDPMorphism (B.dividedPowers W) (g.base.appLE V W hVW).hom)

end Scheme.Crystalline

end AlgebraicGeometry
