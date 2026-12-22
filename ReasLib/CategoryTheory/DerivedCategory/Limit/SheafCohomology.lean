/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer
public import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf.Derived

/-!
# Sheaf Cohomology of the Chaotic Natural-Number Site

This leaf owns the narrow bridge used for the textbook observation that a sequential inverse
limit is global sections on the chaotic site of `ℕ`.  The site-generic derived comparison lives
in `Sites/Cohomology/Derived`; this file only supplies the canonical bottom-topology equivalence
and its sequential specialization.
@stack 091A
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace CategoryTheory.DerivedLimit.NaturalNumbersSite

namespace GlobalSections

#synth IsGrothendieckAbelian (Sheaf (⊥ : GrothendieckTopology ℕ) AddCommGrpCat)
#synth HasExt (Sheaf (⊥ : GrothendieckTopology ℕ) AddCommGrpCat)

/-- Remark 15.87.8 (1) (091A): on the chaotic site of `ℕ`, global sections of the sheaf
corresponding to a sequential inverse system are canonically its inverse limit. -/
@[stacks 091A]
noncomputable def isoLimit :
    (sheafBotEquivalence AddCommGrpCat).inverse ⋙
        Sheaf.Γ (⊥ : GrothendieckTopology ℕ) AddCommGrpCat ≅
      (lim : SequentialInverseSystem AddCommGrpCat ⥤ AddCommGrpCat) :=
  Functor.isoWhiskerLeft
      ((sheafBotEquivalence AddCommGrpCat).inverse)
      (Sheaf.ΓNatIsoLim (⊥ : GrothendieckTopology ℕ) AddCommGrpCat) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (sheafBotEquivalence AddCommGrpCat).counitIso _ ≪≫
    Functor.leftUnitor _

end GlobalSections

namespace Comparison

end Comparison

end CategoryTheory.DerivedLimit.NaturalNumbersSite
