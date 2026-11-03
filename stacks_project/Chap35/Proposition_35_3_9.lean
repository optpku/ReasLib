/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Descent.FaithfullyFlat
public import ReasLib.Algebra.Module.DescentDatum.FaithfullyFlat
import StacksCheckRecall

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u

/- Proposition 35.3.9: For a faithfully flat ring map, every module descent
datum is effective, scalar extension is an equivalence onto descent data with
degree-zero invariants as inverse, and the canonical reconstruction map is an
isomorphism. -/

#check
  (ModuleCat.faithfullyFlatDescentEquivalence :
    ∀ {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A),
      f.FaithfullyFlat →
        (ModuleCat.{u} R ≌
          (ModuleCat.extendRestrictScalarsAdj.{u} f).toComonad.Coalgebra))

#check
  (ModuleCat.faithfullyFlatDescentEquivalence_functor :
    ∀ {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
      (hf : f.FaithfullyFlat),
      (ModuleCat.faithfullyFlatDescentEquivalence f hf).functor =
        CategoryTheory.Comonad.comparison
          (ModuleCat.extendRestrictScalarsAdj.{u} f))

#check
  (ModuleCat.faithfullyFlatDescentEquivalence_inverse :
    ∀ {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
      (hf : f.FaithfullyFlat),
      (ModuleCat.faithfullyFlatDescentEquivalence f hf).inverse =
        ModuleCat.descentPushforward.{u, u, u} f)

