/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.NoetherianAtlas
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.FormalSpectrum.CompleteDVR
public import ReasLib.AlgebraicGeometry.FormalSpectrum.AlgebraMap
public import ReasLib.AlgebraicGeometry.FormalSpace.AdicBaseMap
public import ReasLib.Algebra.Module.IdealPower.TorsionIdeal
public import ReasLib.CategoryTheory.Sites.LocalIsoDescent
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Affine flat loci and torsion quotient completions

The chart/completion comparison descends the same quotient-stage cocone in
both directions by sheaf amalgamation. The torsion-quotient forward map uses
`Scheme.Hom.liftQuotient`; the inverse applies the actual quotient immersion
and the chart descent.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace Opposite TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace.AffineComparison

variable {S : Scheme.{u}} (U : (Over S)ᵒᵖ ⥤ Type u) [IsNoetherianAffine U]

/-- The colimit universal property belongs to the selected genuine presentation. -/
def presentationIsColimit : IsColimit (presentationCocone U) :=
  Classical.choice
    (Classical.choose_spec (Classical.choose_spec
      (instIsDirectedAffineThickeningColimit_presentationDiagram U).exists_colimit)).1

/-- The selected chart comparison is locally surjective by its presentation contract. -/
instance presentationLocallySurjective :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) (presentationCoconeι U) :=
  (Classical.choose_spec (Classical.choose_spec
    (instIsDirectedAffineThickeningColimit_presentationDiagram U).exists_colimit)).2.1

/-- The selected chart comparison is locally injective by the same contract. -/
instance presentationLocallyInjective :
    Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) (presentationCoconeι U) :=
  (Classical.choose_spec (Classical.choose_spec
    (instIsDirectedAffineThickeningColimit_presentationDiagram U).exists_colimit)).2.2

/-- The given chart is an fppf sheaf, as supplied by its presentation. -/
theorem chartIsSheaf : Presheaf.IsSheaf (Scheme.fppfTopology.over S) U :=
  (instIsDirectedAffineThickeningColimit_presentationDiagram U).isSheaf

/-- The actual quotient-stage inclusion into its ambient spectrum over `S`. -/
def stageToAmbient (n : ℕ) :
    (presentationDiagram U).obj n ⟶ Over.mk (chartStructureHom U) :=
  Over.homMk
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (chartIdeal U ^ (n + 1))))) rfl

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [IsCompleteLocalRing A] {hA : Spec (.of A) ⟶ S}
variable {X : (Over S)ᵒᵖ ⥤ Type u} (π : U ⟶ X) 

end AlgebraicGeometry.FormalAlgebraicSpace.AffineComparison

namespace AlgebraicGeometry.FormalAlgebraicSpace

variable {S : Scheme.{u}} {A : Type u} [CommRing A] [IsDomain A]
variable [IsDiscreteValuationRing A] [IsCompleteLocalRing A]
variable (hA : Spec (.of A) ⟶ S) {U : (Over S)ᵒᵖ ⥤ Type u} [IsNoetherianAffine U]

end AlgebraicGeometry.FormalAlgebraicSpace
