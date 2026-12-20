/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Adjunction.CounitHomEquiv
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hom equivalences from a counit locus and a Leray comparison

Two adjunction Hom equivalences compose with a Leray isomorphism to identify maps after a
left adjoint with maps between derived sections.  The construction is independent of any
particular site presentation.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe vA vB vE uA uB uE

namespace CategoryTheory.Adjunction.CounitLeray

variable {A : Type uA} {B : Type uB} {E : Type uE}
variable [Category.{vA} A] [Category.{vB} B] [Category.{vE} E]
variable {L : E ⥤ A} {R : A ⥤ E} (sectionsAdj : L ⊣ R)
variable (P : ObjectProperty A) (hP : P ≤ sectionsAdj.counitIsoProperty)
variable {F : A ⥤ B} {G : B ⥤ A} (changeAdj : F ⊣ G)
variable (Rtau : B ⥤ E) (leray : Rtau ≅ G ⋙ R)

/-- Lemma 21.43.13 (0H0T): the topology-change adjunction, the sections equivalence on
the counit locus, and the Leray comparison give the canonical local Hom equivalence. -/
@[stacks 0H0T]
noncomputable abbrev homEquiv (K : P.FullSubcategory) (M : B) :
    (F.obj K.obj ⟶ M) ≃ (R.obj K.obj ⟶ Rtau.obj M) :=
  (changeAdj.homEquiv K.obj M).trans
    ((sectionsAdj.homEquiv_of_counitIsoOn P hP K (G.obj M)).trans
      (Iso.homCongr (Iso.refl (R.obj K.obj)) (leray.app M).symm))

end CategoryTheory.Adjunction.CounitLeray
