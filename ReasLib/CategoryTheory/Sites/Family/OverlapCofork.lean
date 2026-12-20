/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Over
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Presheaf
public import ReasLib.CategoryTheory.Limits.ChosenPullback.Canonical

/-!
# Overlap coforks of fixed-target families

Formal coproducts of arrows to a fixed target have a pairwise-overlap family, two projection
maps, and an augmented cofork of representable presheaves, independently of any topology.
-/

@[expose] public section

noncomputable section

universe w v u v' u'

namespace CategoryTheory

open Limits Opposite

namespace Limits.FormalCoproduct

variable {D : Type u} [Category.{v} D] {V : D}

/-- The chosen pullback of two structure arrows in a fixed-target formal coproduct. -/
noncomputable def chosenOverlap (K : FormalCoproduct.{w} (CategoryTheory.Over V))
    [K.toPresieve.HasPairwisePullbacks] (i j : K.I) :
    ChosenPullback (K.obj i).hom (K.obj j).hom :=
  ChosenPullback.ofHasPullbackProof
    (Presieve.HasPairwisePullbacks.has_pullbacks (R := K.toPresieve)
      (Presieve.ofArrows.mk i) (Presieve.ofArrows.mk j))

/-- The family of pairwise overlaps of the members of `K`, indexed by ordered pairs. -/
noncomputable def overlapFamily (K : FormalCoproduct.{w} (CategoryTheory.Over V))
    [K.toPresieve.HasPairwisePullbacks] : FormalCoproduct.{w} (CategoryTheory.Over V) :=
  ofArrows
    (fun ij : K.I × K.I ↦ (chosenOverlap K ij.1 ij.2).pullback)
    (fun ij ↦ (chosenOverlap K ij.1 ij.2).p)

variable {C : Type u'} [Category.{v'} C]

end Limits.FormalCoproduct

end CategoryTheory
