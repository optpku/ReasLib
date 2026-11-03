/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Colimits
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

/- Lemma 30.6.1: for a quasi-compact and quasi-separated morphism of schemes `f : X ⟶ S`, the
canonical map from the filtered colimit of the degree-`p` higher direct images of abelian sheaves
to the degree-`p` higher direct image of their filtered colimit is an isomorphism. -/

