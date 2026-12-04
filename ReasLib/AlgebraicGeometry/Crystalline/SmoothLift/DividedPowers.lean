/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.RingTheory.DividedPowers.Extension.Construction
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Crystalline.Object
public import ReasLib.AlgebraicGeometry.Crystalline.Site
public import ReasLib.AlgebraicGeometry.Crystalline.Affine

/-!
# The closed fibre of a lift over a divided-power base

For a scheme `Y` over `S = Spec A` and the closed subscheme `S₀` cut out by an
ideal sheaf on `S`, `smoothLift` is the fibre product `Y ×ₛ S₀`.
Its projections give the inclusion into `Y` and the structure map to `S₀`.
The pullback construction applies to any morphism `Y → S` and provides the
closed fibre used in the smooth-lift setting.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Crystalline
open CrystallineObject

universe u

namespace AlgebraicGeometry.Scheme.Crystalline

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {A : Type u} [CommRing A] {IA : Ideal A} (γA : DividedPowers IA)
variable {Y : Scheme.{u}} (yToS : Y ⟶ Spec.{u} (.of A))
variable (I : (Spec.{u} (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec.{u} (.of A)).affineOpens, DividedPowers (I.ideal V))
variable (h_compatible :
  ∀ (V : (Spec.{u} (.of A)).affineOpens) (f : Γ(Spec.{u} (.of A), V)),
    (γS V).IsDPMorphism (γS ((Spec.{u} (.of A)).affineBasicOpen f))
      ((Spec.{u} (.of A)).presheaf.map
        (homOfLE ((Spec.{u} (.of A)).basicOpen_le f)).op).hom)
variable (hI : Scheme.Crystalline.Affine.idealCompatible IA I)
variable (hγ : Scheme.Crystalline.Affine.dividedPowersCompatible IA γA I γS)

/-- Closed fibre `X = Y ×_S S₀` of a smooth lift `Y → Spec A` along `S₀ = V(I)`. -/
def smoothLift : Scheme.{u} :=
  pullback yToS I.subschemeι

/-- Closed immersion of the closed fibre into the smooth lift. -/
def smoothLift_inclusion : smoothLift yToS I ⟶ Y :=
  pullback.fst yToS I.subschemeι

/-- Structure map of the closed fibre over `S₀ = V(I)`. -/
def smoothLift_x₀ : smoothLift yToS I ⟶ I.subscheme :=
  pullback.snd yToS I.subschemeι

end AlgebraicGeometry.Scheme.Crystalline
