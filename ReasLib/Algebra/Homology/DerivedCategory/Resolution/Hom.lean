/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Cohomology
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived Hom from K-Projective and K-Injective Resolutions

This leaf packages the canonical Hom-set equivalences obtained by combining the
homotopy-to-derived localization with a quasi-isomorphic K-projective source or K-injective
target. It is independent of any particular construction of resolutions.
-/

open CategoryTheory ComplexShape DerivedCategory HomotopyCategory

noncomputable section

universe r w v u

namespace CochainComplex.Resolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Lemma 22.22.3 (1): a quasi-isomorphic K-projective source computes morphisms in the derived
category. -/
@[stacks 09KY]
noncomputable def projectiveHomEquiv
    (P M N : CochainComplex C ℤ) (q : P ⟶ M) [P.IsKProjective]
    [IsIso (DerivedCategory.Q.map q)] :
    ((HomotopyCategory.quotient C (up ℤ)).obj P ⟶
        (HomotopyCategory.quotient C (up ℤ)).obj N) ≃
      (DerivedCategory.Q.obj M ⟶ DerivedCategory.Q.obj N) :=
  by
    refine (Equiv.ofBijective
      ((DerivedCategory.Qh (C := C)).map
        (X := (HomotopyCategory.quotient C (up ℤ)).obj P)
        (Y := (HomotopyCategory.quotient C (up ℤ)).obj N)) ?_).trans ?_
    · exact IsKProjective.Qh_map_bijective P ((HomotopyCategory.quotient C (up ℤ)).obj N)
    · exact Iso.homCongr
        ((quotientCompQhIso C).app P ≪≫ asIso (DerivedCategory.Q.map q))
        ((quotientCompQhIso C).app N)

/-- Lemma 22.22.3 (2): a quasi-isomorphic K-injective target computes morphisms in the derived
category. -/
@[stacks 09KY]
noncomputable def injectiveHomEquiv
    (M N I : CochainComplex C ℤ) (i : N ⟶ I) [I.IsKInjective]
    [IsIso (DerivedCategory.Q.map i)] :
    ((HomotopyCategory.quotient C (up ℤ)).obj M ⟶
        (HomotopyCategory.quotient C (up ℤ)).obj I) ≃
      (DerivedCategory.Q.obj M ⟶ DerivedCategory.Q.obj N) :=
  by
    refine (Equiv.ofBijective
      ((DerivedCategory.Qh (C := C)).map
        (X := (HomotopyCategory.quotient C (up ℤ)).obj M)
        (Y := (HomotopyCategory.quotient C (up ℤ)).obj I)) ?_).trans ?_
    · exact IsKInjective.Qh_map_bijective ((HomotopyCategory.quotient C (up ℤ)).obj M) I
    · exact Iso.homCongr
        ((quotientCompQhIso C).app M)
        ((quotientCompQhIso C).app I ≪≫ (asIso (DerivedCategory.Q.map i)).symm)

/- The additive equivalence is the primary downstream surface.  Keep its two variablewise
naturalities explicit so clients do not need to unfold the localization composite. -/

end CochainComplex.Resolution
