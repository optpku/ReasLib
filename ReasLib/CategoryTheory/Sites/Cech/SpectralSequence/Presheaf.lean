/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Abutment
public import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cech spectral sequences for locally surjective presheaf maps

A locally surjective map of type-valued presheaves determines a first-quadrant spectral sequence.
Its first page is cohomology over the sheafified Cech nerve, and it converges to cohomology over
the target presheaf.  The primary owner is natural in the abelian coefficient sheaf.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe z w v u

namespace CategoryTheory.Presheaf.Cech

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasSheafify J (Type (max w v))]
variable [HasSheafify J AddCommGrpCat.{max w v}]
variable [HasExt.{z} (Sheaf J AddCommGrpCat.{max w v})]

/-- The Cech nerve of a presheaf map after applying set-valued sheafification. -/
@[stacks 079Z "sheafified Cech nerve"]
abbrev sheafifiedNerve
    {K K' : Cᵒᵖ ⥤ Type (max w v)} (φ : K' ⟶ K) :
    SimplicialObject (Sheaf J (Type (max w v))) :=
  (Arrow.mk ((presheafToSheaf J (Type (max w v))).map φ)).cechNerve

/-- The degree-`p` object of the sheafified Cech nerve of a presheaf map. -/
@[stacks 079Z "sheafified Cech level"]
abbrev sheafifiedLevel
    {K K' : Cᵒᵖ ⥤ Type (max w v)} (φ : K' ⟶ K) (p : ℕ) :
    Sheaf J (Type (max w v)) :=
  (sheafifiedNerve φ).obj (op (SimplexCategory.mk p))

/-- The first-page target in bidegree `(p, q)`, functorial in the coefficient sheaf. -/
@[stacks 079Z "Cech spectral-sequence first-page target"]
abbrev pageOneFunctor
    {K K' : Cᵒᵖ ⥤ Type (max w v)} (φ : K' ⟶ K) (p q : ℕ) :
    Sheaf J AddCommGrpCat.{max w v} ⥤ AddCommGrpCat.{z} :=
  Sheaf.cohomologyOverSheafFunctor (sheafifiedLevel φ p) q

/-- The abutment target, namely cohomology over the target presheaf. -/
@[stacks 079Z "Cech spectral-sequence abutment target"]
abbrev abutmentFunctor
    (K : Cᵒᵖ ⥤ Type (max w v)) (n : ℕ) :
    Sheaf J AddCommGrpCat.{max w v} ⥤ AddCommGrpCat.{z} :=
  Sheaf.cohomologyOverPresheafFunctor J K n

/-- Evaluation of a coefficient-natural spectral-sequence functor on its first page at
bidegree `(p, q)`. -/
@[stacks 079Z "Cech spectral-sequence first-page source"]
abbrev pageOneSource
    (E : Sheaf J AddCommGrpCat.{max w v} ⥤
      CohomologicalSpectralSequenceNat AddCommGrpCat.{z} 1)
    (p q : ℕ) : Sheaf J AddCommGrpCat.{max w v} ⥤ AddCommGrpCat.{z} :=
  E ⋙ SpectralSequence.pageFunctor AddCommGrpCat.{z} _ 1 (1 : ℤ) ⋙
    HomologicalComplex.eval AddCommGrpCat.{z} _ (p, q)

namespace SpectralSequenceSystem

variable {K K' : Cᵒᵖ ⥤ Type (max w v)} {φ : K' ⟶ K}

end SpectralSequenceSystem

end CategoryTheory.Presheaf.Cech
