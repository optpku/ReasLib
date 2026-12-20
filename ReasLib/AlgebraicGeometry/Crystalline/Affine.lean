/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Module
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Affine compatibility for crystalline bases

For a base of the form `Spec A`, this module relates its ideal sheaf and
divided powers to a divided-power ideal of `A` via the global sections
isomorphism. It also expresses when a map from `Spec C` into the closed
subscheme induces the morphism to `Spec A` defined by the algebra map
`A → C`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CrystallineModuleSheaf

universe u

namespace AlgebraicGeometry.Scheme.Crystalline

namespace Affine

variable {A : Type u} [CommRing A] {C : Type u} [CommRing C] [Algebra A C]

/-- The ideal sheaf on `Spec A` is the one associated with `IA`. -/
def idealCompatible (IA : Ideal A) (I : (Spec.{u} (.of A)).IdealSheafData) : Prop :=
  I = Scheme.IdealSheafData.ofIdealTop
    (Ideal.comap (Scheme.ΓSpecIso (.of A)).hom.hom IA)

/-- Global divided powers on `Spec A` recover `γA` along `ΓSpecIso`. -/
def dividedPowersCompatible (IA : Ideal A) (γA : DividedPowers IA)
    (I : (Spec.{u} (.of A)).IdealSheafData)
    (γS : ∀ V : (Spec.{u} (.of A)).affineOpens, DividedPowers (I.ideal V)) : Prop :=
  DividedPowers.IsDPMorphism γA
    (γS ⟨⊤, isAffineOpen_top (Spec (.of A))⟩)
    (Scheme.ΓSpecIso (.of A)).inv.hom

/-- The structure map of `Spec C` into the closed fibre is induced by `algebraMap A C`. -/
def structureMapCompatible
    (I : (Spec.{u} (.of A)).IdealSheafData)
    (x₀ : Spec.{u} (.of C) ⟶ I.subscheme) : Prop :=
  x₀ ≫ I.subschemeι = Spec.map (CommRingCat.ofHom (algebraMap A C))

/-- The structure map of `Spec C` over `V(I)` recovers `Spec.map` of `algebraMap A C`. -/
theorem structureMapCompatible.apply
    {I : (Spec.{u} (.of A)).IdealSheafData}
    {x₀ : Spec.{u} (.of C) ⟶ I.subscheme}
    (h : structureMapCompatible I x₀) :
    x₀ ≫ I.subschemeι = Spec.map (CommRingCat.ofHom (algebraMap A C)) :=
  h

end Affine

end AlgebraicGeometry.Scheme.Crystalline
