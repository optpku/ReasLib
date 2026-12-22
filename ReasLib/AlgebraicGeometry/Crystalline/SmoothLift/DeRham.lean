/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Crystalline.SmoothLift.DividedPowers
public import ReasLib.AlgebraicGeometry.Crystalline.Module.Sections
public import ReasLib.AlgebraicGeometry.Crystalline.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.StandardSmall
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.Algebra.Category.CommRingCat.Colimits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.PullbackSections
public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.AlgebraicGeometry.Scheme.Module.DeRham.Terms
public import ReasLib.AlgebraicGeometry.Scheme.Module.AffineSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Differentials.Affine
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.Calculus
public import ReasLib.AlgebraicGeometry.Scheme.Sheaf.AffineBasis
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.AlgebraicGeometry.Crystalline.Connection.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Affine charts for the de Rham complex of a smooth lift

For a smooth scheme `Y` over an affine divided-power base `Spec A`, the
structure morphism gives the ring of sections of each affine open `U` an
`A`-algebra structure. The affine chart maps its spectrum into `Y`.
Quotienting the chart ring by the ideal of the closed fibre gives the
corresponding chart on that fibre. These maps provide the affine setup for
the de Rham complex of the lift.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Crystalline
universe u
namespace AlgebraicGeometry.Scheme.Crystalline.SmoothLift.Affine

variable {p : ℕ} [Fact p.Prime]
variable {A : Type u} [CommRing A] {IA : Ideal A} (γA : DividedPowers IA)
variable {Y : Scheme.{u}} (yToS : Y ⟶ Spec (.of A)) [Smooth yToS]
variable (I : (Spec (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (I.ideal V))
variable (hc : ∀ (V : (Spec (.of A)).affineOpens) (a : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen a))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le a)).op).hom)
variable (hI : Scheme.Crystalline.Affine.idealCompatible IA I) (hγ : Scheme.Crystalline.Affine.dividedPowersCompatible IA γA I γS)
variable (hpnil : IsNilpotent (p : A)) (U : Y.affineOpens)

/-- The algebra on affine chart functions is induced by the actual
structure morphism to Spec A. -/
noncomputable abbrev chartAlgebra : Algebra A Γ(Y, U.1) :=
  (Scheme.Hom.sectionsMap yToS U).toAlgebra

/-- The actual affine chart map Spec Γ(Y,U) → Y. -/
noncomputable def chart : Spec (.of Γ(Y, U.1)) ⟶ Y :=
  U.property.isoSpec.inv ≫ U.1.ι

/-- The quotient closed-fibre chart uses the kernel subscheme's canonical
affine cover followed by the inverse of the closed immersion's image map.
No existentially chosen scheme isomorphism is introduced. -/
noncomputable def fibre :
    Spec (.of (Γ(Y, U.1) ⧸ (smoothLift_inclusion yToS I).ker.ideal U)) ⟶ smoothLift yToS I := by
  -- Local instance justification (defeq pin): expose the actual pullback closed immersion to infer its image isomorphism.
  letI : IsClosedImmersion (smoothLift_inclusion yToS I) := by
    change IsClosedImmersion (pullback.fst yToS I.subschemeι)
    infer_instance
  exact (smoothLift_inclusion yToS I).ker.subschemeCover.f U ≫
    inv (smoothLift_inclusion yToS I).toImage

end AlgebraicGeometry.Scheme.Crystalline.SmoothLift.Affine

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Crystalline
open CrystallineModuleSheaf
namespace AlgebraicGeometry.Scheme.Crystalline.SmoothLift

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {IA : Ideal A} (γA : DividedPowers IA)
variable {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A)) [Smooth f]
variable (I : (Spec (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (I.ideal V))
variable (hc : ∀ (V : (Spec (.of A)).affineOpens) (a : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen a))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le a)).op).hom)
variable (hI : Scheme.Crystalline.Affine.idealCompatible IA I) (hγ : Scheme.Crystalline.Affine.dividedPowersCompatible IA γA I γS)
variable (hpnil : IsNilpotent (p : A))

end AlgebraicGeometry.Scheme.Crystalline.SmoothLift
