/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaves.Simplicial.Augmentation.HigherDirectImage
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Functor TopologicalSpace TopCat

universe u

/- Lemma 85.2.11: for an augmentation of a simplicial space and an abelian sheaf,
the higher direct image is the sheaf associated to the cohomology presheaf on
open preimages of the augmentation. -/

