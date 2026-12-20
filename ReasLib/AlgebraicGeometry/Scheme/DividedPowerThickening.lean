/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening

/-!
# Divided-power thickenings of schemes

An ideal sheaf on a scheme can carry divided powers on its sections over affine opens.
Compatibility requires restriction to an affine basic open to preserve the divided powers.
The resulting closed subscheme is a divided-power thickening when its canonical closed
immersion is a scheme-theoretic thickening. The module also gives a formulation with
an explicit quasi-coherence hypothesis on the ideal sheaf.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A divided-power structure on an ideal sheaf defines a divided-power thickening
when its canonical closed immersion is a scheme-theoretic thickening. -/
def IsDividedPowerThickening (T : Scheme.{u}) (J : T.IdealSheafData)
    (γ : ∀ V : T.affineOpens, DividedPowers (J.ideal V))
    (h_compatible :
      ∀ (V : T.affineOpens) (f : Γ(T, V)),
        (γ V).IsDPMorphism (γ (T.affineBasicOpen f))
          (T.presheaf.map (homOfLE (T.basicOpen_le f)).op).hom) : Prop :=
  let _ := h_compatible
  IsThickening J.subschemeι

/-- A divided power scheme with a quasi-coherent ideal sheaf is a divided power
thickening when its canonical closed immersion is a scheme-theoretic thickening. -/
def IsDividedPowerSchemeThickening (T : Scheme.{u}) (J : T.IdealSheafData)
    (h_quasiCoherent : J.toModule.IsQuasicoherent)
    (γ : ∀ V : T.affineOpens, DividedPowers (J.ideal V))
    (h_compatible :
      ∀ (V : T.affineOpens) (f : Γ(T, V)),
        (γ V).IsDPMorphism (γ (T.affineBasicOpen f))
          (T.presheaf.map (homOfLE (T.basicOpen_le f)).op).hom) : Prop :=
  let _ := h_quasiCoherent
  let _ := h_compatible
  IsThickening J.subschemeι

end AlgebraicGeometry
