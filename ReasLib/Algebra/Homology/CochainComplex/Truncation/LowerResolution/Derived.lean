/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.LowerResolution
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Presentation.Morphism.Definition

@[expose] public section

/-!
# Derived Comparisons for Lower-Truncation Towers

This leaf sends the canonical lower-truncation tower of a cochain complex to
its derived category and specializes the generic `HomotopyLimit.Comparison`
bundle to that tower.  It does not choose a derived category instance or a
Milnor product presentation.
-/

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe w u v

namespace CochainComplex.LowerTruncation

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

/-- Stacks 070M: the canonical lower-truncation diagram after passage to the derived category.
-/
@[stacks 070M]
noncomputable def derivedTower (K : CochainComplex 𝒜 ℤ) :
    SequentialInverseSystem (DerivedCategory 𝒜) :=
  diagram K ⋙ DerivedCategory.Q

/-- Stacks 070M: the canonical map from a complex to the `n`th derived lower-truncation stage.
-/
@[stacks 070M]
noncomputable abbrev derivedToStage (K : CochainComplex 𝒜 ℤ) (n : ℕ) :
    DerivedCategory.Q.obj K ⟶ (derivedTower K).obj (op n) :=
  DerivedCategory.Q.map (K.πTruncGE (index n))

/-- The canonical derived maps to lower truncations commute with the successor transition. -/
@[reassoc (attr := simp), stacks 070M]
theorem derivedToStage_comp_transition (K : CochainComplex 𝒜 ℤ) (n : ℕ) :
    derivedToStage K (n + 1) ≫ (derivedTower K).transitionMap (Nat.le_succ n) =
      derivedToStage K n := by
  change DerivedCategory.Q.map (K.πTruncGE (index (n + 1))) ≫
    DerivedCategory.Q.map ((diagram K).map (homOfLE (Nat.le_succ n)).op) =
      DerivedCategory.Q.map (K.πTruncGE (index n))
  have h_step : (diagram K).map (homOfLE (Nat.le_succ n)).op = step K n :=
    Functor.ofOpSequence_map_homOfLE_succ (step K) n
  calc
    _ = DerivedCategory.Q.map (K.πTruncGE (index (n + 1))) ≫
        DerivedCategory.Q.map (step K n) :=
      congrArg (fun f : stage K (n + 1) ⟶ stage K n =>
        DerivedCategory.Q.map (K.πTruncGE (index (n + 1))) ≫ DerivedCategory.Q.map f) h_step
    _ = DerivedCategory.Q.map (K.πTruncGE (index (n + 1)) ≫ step K n) :=
      (DerivedCategory.Q.map_comp (K.πTruncGE (index (n + 1))) (step K n)).symm
    _ = DerivedCategory.Q.map (K.πTruncGE (index n)) := by
      refine congrArg (fun f : K ⟶ stage K n => DerivedCategory.Q.map f) ?_
      letI : (K.truncGE (index n)).IsStrictlyGE (index (n + 1)) :=
        (K.truncGE (index n)).isStrictlyGE_of_ge (index (n + 1)) (index n)
          (neg_le_neg (Int.ofNat_le_ofNat_of_le (Nat.le_succ (n + 1))))
      dsimp only [step, truncGEMapOfLE]
      rw [← Category.assoc, CochainComplex.πTruncGE_naturality,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id]

namespace Comparison.Exists

end Comparison.Exists

end CochainComplex.LowerTruncation
