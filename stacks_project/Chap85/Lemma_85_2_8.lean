/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaves.Simplicial.Augmentation
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.SimplicialObject CategoryTheory.Limits
open TopologicalSpace Opposite
open scoped Simplicial CategoryTheory.MorphismOfTopoiIn

universe u

variable {Y : SimplicialObject TopCat.{u}} {X : TopCat.{u}} (a : Y ⟶ constSpace X)

/- Lemma 85.2.8: an augmentation induces a canonical morphism of sheaf topoi. -/

/- Lemma 85.2.8 (1): inverse image restricts to degreewise topological inverse image. -/

/- Lemma 85.2.8 (2): augmentation maps commute with the simplicial structure maps. -/

/- Lemma 85.2.8 (3): the composite with a component morphism is the component map. -/

/- Lemma 85.2.8 (4): direct image is the equalizer of the two coface-induced maps. -/

