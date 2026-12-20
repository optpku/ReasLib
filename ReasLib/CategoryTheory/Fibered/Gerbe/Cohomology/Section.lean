/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.CategoryTheory.Sites.Family.Covering
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.CategoryTheory.Fibered.InGroupoids.AbelianAutomorphisms
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomological section criterion for abelian gerbes

This leaf owns the cofinal vanishing hypothesis used to kill the local torsor and overlap
obstructions, together with the resulting section-existence statement for an abelian gerbe.  The
degree-parametric predicate is the reusable layer; the long degree-one name is retained only as a
source-facing specialization for Lemma 21.11.1.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits
open SemiRepresentableFamily.Over

noncomputable section

universe w v u uS vS

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace Sheaf.Cech

/-- A sheaf has cofinally vanishing degree-`p` cohomology on the members and pairwise overlaps of
refinements of every covering family of `U`. -/
@[stacks 0CK0 "cofinal vanishing on terms and overlaps"]
def CofinalH
    (G : Sheaf J AddCommGrpCat.{vS}) (U : C)
    [Limits.HasFiniteProducts (Over U)]
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{vS}]
    [∀ X : C, HasExt (Sheaf (J.over X) AddCommGrpCat.{vS})]
    (p : ℕ) : Prop :=
  ∀ (ι : Type w) (V : ι → Over U), (J.over U).CoversTop V →
    ∃ (κ : Type w) (W : κ → Over U),
      (J.over U).CoversTop W ∧
        Refines
          (ofArrows (fun i ↦ (W i).left) fun i ↦ (W i).hom)
          (ofArrows (fun i ↦ (V i).left) fun i ↦ (V i).hom) ∧
        (∀ i : κ, IsZero <| AddCommGrpCat.of ((G.over (W i).left).H p)) ∧
        ∀ i j : κ, IsZero <| AddCommGrpCat.of ((G.over ((Limits.prod (W i) (W j)).left)).H p)

namespace CofinalH

end CofinalH

end Sheaf.Cech

namespace Sheaf

/-- The source-facing degree-one specialization of `Sheaf.Cech.CofinalH`. -/
@[stacks 0CK0 "cofinal H1 vanishing on terms and overlaps"]
abbrev HasCofinalCoveringsWithVanishingH1OnTermsAndOverlaps
    (G : Sheaf J AddCommGrpCat.{vS}) (U : C)
    [Limits.HasFiniteProducts (Over U)]
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{vS}]
    [∀ X : C, HasExt (Sheaf (J.over X) AddCommGrpCat.{vS})] : Prop :=
  Cech.CofinalH.{w} G U 1

end Sheaf

namespace IsGerbe

end IsGerbe

end CategoryTheory
