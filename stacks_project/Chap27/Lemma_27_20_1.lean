/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.TwistComparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

#check
  (AlgebraicGeometry.Scheme.Hom.pulledBackTwistPiece :
    ∀ {S X Y : AlgebraicGeometry.Scheme.{u}} {p' : Y ⟶ S}
      (P' : AlgebraicGeometry.Scheme.Hom.RelativeProjPresentation p')
      (iso : X ≅ Y) (n : ℤ),
      X.Modules)

#check
  (AlgebraicGeometry.Scheme.Hom.pulledBackTwistSection :
    ∀ {S X Y : AlgebraicGeometry.Scheme.{u}} {p' : Y ⟶ S}
      (P' : AlgebraicGeometry.Scheme.Hom.RelativeProjPresentation p')
      (iso : X ≅ Y) (n : ℤ) (U : X.Opensᵒᵖ),
      ModuleCat (X.presheaf.obj U))

#check
  (AlgebraicGeometry.Scheme.Hom.pulledBackTwistOpenSections :
    ∀ {S X Y : AlgebraicGeometry.Scheme.{u}} {p : X ⟶ S} {p' : Y ⟶ S}
      (P' : AlgebraicGeometry.Scheme.Hom.RelativeProjPresentation p')
      (iso : X ≅ Y) (n : ℤ) (V : S.Opens),
      AddCommGrpCat)

#check
  (AlgebraicGeometry.Scheme.Hom.RelativeProjPresentationTwistComparison.pulledBackTwistGraded :
    ∀ {S X Y : AlgebraicGeometry.Scheme.{u}} {p' : Y ⟶ S}
      {P' : AlgebraicGeometry.Scheme.Hom.RelativeProjPresentation p'}
      (iso : X ≅ Y),
      CategoryTheory.GradedObject ℤ X.Modules)

/- Lemma 27.20.1: if two relative projective-spectrum presentations differ by twisting every
graded algebra piece by the corresponding integral tensor power of an invertible module, then
their relative projective spectra and twist families admit the compatible comparison. -/

