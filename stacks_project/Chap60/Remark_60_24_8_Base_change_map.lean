/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Cohomology.StructureBaseChange
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Crystalline CrystallineRingedGeometry CrystallineCoefficients

universe u

section

variable {S X : Scheme.{u}} (I : S.IdealSheafData)
  (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
  (hc : ∀ (V : S.affineOpens) (a : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen a))
      (S.presheaf.map (homOfLE (S.basicOpen_le a)).op).hom)
  (x₀ : X ⟶ I.subscheme)

variable {p : ℕ} [Fact p.Prime]
variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (hpX : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))

variable {S' X' : Scheme.{u}} (I' : S'.IdealSheafData)
  (γ' : ∀ V : S'.affineOpens, DividedPowers (I'.ideal V))
  (hc' : ∀ (V : S'.affineOpens) (a : Γ(S', V)),
    (γ' V).IsDPMorphism (γ' (S'.affineBasicOpen a))
      (S'.presheaf.map (homOfLE (S'.basicOpen_le a)).op).hom)
  (s' : S' ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
  (x'₀ : X' ⟶ I'.subscheme) (f : X ⟶ X')
  (g : DividedPowerSchemeHom I I' s s') (hf : f ≫ x'₀ = x₀ ≫ g.zeroFiberMap)
  (hpX' : ∀ U : X'.affineOpens, IsNilpotent (p : Γ(X', U)))
  (hγ : ∀ (V : S'.affineOpens) (W : S.affineOpens) (hVW : W.1 ≤ g.base ⁻¹ᵁ V.1),
    (γ' V).IsDPMorphism (γ W) (g.base.appLE V W hVW).hom)

variable [IsAffine S] [IsAffine S']

/- Remark 60.24.8 (Base change map) (1): the canonical crystalline base-change map to the
small Zariski bases, with ordinary pullback coefficients. -/

/- Remark 60.24.8 (Base change map) (2): on global sections this yields the crystalline
cohomology base-change map in the derived category of the affine base ring. -/

end

