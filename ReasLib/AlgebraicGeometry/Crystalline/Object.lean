/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.DividedPowerThickening
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.RingTheory.Localization.AtPrime.Int

/-!
# Crystalline objects and their morphisms

Fix a scheme `S` with a divided-power ideal sheaf `I` and a scheme `X`
over the closed subscheme defined by `I`. A `CrystallineObject` consists
of a scheme `U` over `X` and a thickening `U ⟶ T` over `S`. The
kernel ideal of the immersion carries divided powers compatible with
restriction to affine basic opens.

A `CrystallineObject.Hom` gives maps on the sources and thickenings that
commute with the immersions and structure maps. On affine sections the
thickening map pulls the target ideal into the source ideal and preserves
the divided powers.
-/

open AlgebraicGeometry CategoryTheory

@[expose] public section

universe u

/-- The explicit data of a crystalline object in the fixed divided-power setup: a source
object `U ⟶ X`, a divided-power thickening `U ⟶ T ⟶ S`, and its compatibility data. -/
structure CrystallineObject (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme) where
  /-- The source scheme over `X`. -/
  source : Over X
  /-- The thickening scheme and its structure morphism to `S`. -/
  thickening : Scheme.{u}
  thickeningToBase : thickening ⟶ S
  /-- The closed immersion from the source into the thickening. -/
  inclusion : source.left ⟶ thickening
  /-- The ideal sheaf carrying the divided-power structure on the thickening. -/
  ideal : thickening.IdealSheafData
  gamma : ∀ V : thickening.affineOpens, DividedPowers (ideal.ideal V)
  thickening_compatible :
    ∀ (V : thickening.affineOpens) (f : Γ(thickening, V)),
      (gamma V).IsDPMorphism (gamma (thickening.affineBasicOpen f))
        (thickening.presheaf.map (homOfLE (thickening.basicOpen_le f)).op).hom
  /-- The divided-power ideal defines a scheme-theoretic thickening. -/
  isThickening : IsDividedPowerThickening thickening ideal gamma thickening_compatible
  /-- The stored inclusion itself is a thickening, not merely the canonical
  immersion attached to an unrelated ideal. -/
  inclusion_isThickening : IsThickening inclusion
  /-- The divided-power ideal is exactly the ideal defining the stored inclusion. -/
  ideal_eq_ker : ideal = inclusion.ker
  /-- The structure morphisms commute with the fixed map from the special fibre. -/
  source_comm : inclusion ≫ thickeningToBase = source.hom ≫ x₀ ≫ I.subschemeι

/-- The crystalline compatibility predicate for an object in the fixed setup. -/
def IsCrystallineObject {S : Scheme.{u}} {I : S.IdealSheafData}
    {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
    {h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
    {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
    (T : CrystallineObject S I γ h_compatible X x₀) : Prop :=
  IsDividedPowerThickening T.thickening T.ideal T.gamma T.thickening_compatible ∧
    IsThickening T.inclusion ∧ T.ideal = T.inclusion.ker ∧
    (T.inclusion ≫ T.thickeningToBase = T.source.hom ≫ x₀ ≫ I.subschemeι)

/-- A crystalline object satisfies its thickening, defining-ideal, and structural-square conditions. -/
theorem CrystallineObject.spec {S : Scheme.{u}} {I : S.IdealSheafData}
    {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
    {h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
    {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
    (T : CrystallineObject S I γ h_compatible X x₀) : IsCrystallineObject T :=
  ⟨T.isThickening, T.inclusion_isThickening, T.ideal_eq_ker, T.source_comm⟩

/-- A morphism of crystalline objects consists of maps on the source and thickening together with
the square, base, ideal, and divided-power compatibility conditions. -/
structure CrystallineObject.Hom {S : Scheme.{u}} {I : S.IdealSheafData}
    {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
    {h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
    {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
    (A B : CrystallineObject S I γ h_compatible X x₀) where
  /-- The induced morphism between source objects over `X`. -/
  source : A.source ⟶ B.source
  /-- The induced morphism between the thickening schemes. -/
  thickening : A.thickening ⟶ B.thickening
  source_comm : source.left ≫ B.inclusion = A.inclusion ≫ thickening
  base_comm : thickening ≫ B.thickeningToBase = A.thickeningToBase
  /-- The pullback of the target ideal is contained in the source ideal. -/
  ideal_compatible : B.ideal.comap thickening ≤ A.ideal
  /-- The affine-section maps preserve the divided-power operations. -/
  dividedPowers_compatible :
    ∀ (V : B.thickening.affineOpens) (W : A.thickening.affineOpens)
      (hVW : W.1 ≤ thickening ⁻¹ᵁ V.1),
      (B.gamma V).IsDPMorphism (A.gamma W)
        (thickening.appLE V W hVW).hom

/-- A crystalline morphism commutes with source inclusions and base maps and preserves
both the defining ideals and their divided-power operations. -/
theorem CrystallineObject.Hom.spec {S : Scheme.{u}} {I : S.IdealSheafData}
    {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
    {h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
    {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
    (A B : CrystallineObject S I γ h_compatible X x₀)
    (f : CrystallineObject.Hom A B) :
    (f.source.left ≫ B.inclusion = A.inclusion ≫ f.thickening) ∧
    (f.thickening ≫ B.thickeningToBase = A.thickeningToBase) ∧
    (B.ideal.comap f.thickening ≤ A.ideal) ∧
    (∀ (V : B.thickening.affineOpens) (W : A.thickening.affineOpens)
      (hVW : W.1 ≤ f.thickening ⁻¹ᵁ V.1),
      (B.gamma V).IsDPMorphism (A.gamma W) (f.thickening.appLE V W hVW).hom) :=
  ⟨f.source_comm, f.base_comm, f.ideal_compatible, f.dividedPowers_compatible⟩

namespace CrystallineObject.Hom

end CrystallineObject.Hom

/-- Construct a crystalline object from its source, thickening, divided powers, and compatibility laws. -/
noncomputable def CrystallineObject.of {S : Scheme.{u}} (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme) (source : Over X)
    (thickening : Scheme.{u}) (thickeningToBase : thickening ⟶ S)
    (inclusion : source.left ⟶ thickening) (ideal : thickening.IdealSheafData)
    (gamma : ∀ V : thickening.affineOpens, DividedPowers (ideal.ideal V))
    (thickening_compatible :
      ∀ (V : thickening.affineOpens) (f : Γ(thickening, V)),
        (gamma V).IsDPMorphism (gamma (thickening.affineBasicOpen f))
          (thickening.presheaf.map (homOfLE (thickening.basicOpen_le f)).op).hom)
    (isThickening : IsDividedPowerThickening thickening ideal gamma thickening_compatible)
    (inclusion_isThickening : IsThickening inclusion)
    (ideal_eq_ker : ideal = inclusion.ker)
    (source_comm : inclusion ≫ thickeningToBase = source.hom ≫ x₀ ≫ I.subschemeι) :
    CrystallineObject S I γ h_compatible X x₀ :=
  { source, thickening, thickeningToBase, inclusion, ideal, gamma, thickening_compatible,
    isThickening, inclusion_isThickening, ideal_eq_ker, source_comm }

variable {S : Scheme.{u}} {I : S.IdealSheafData}
  {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
  {h_compatible : ∀ (V : S.affineOpens) (f : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
      (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
  {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}

end
