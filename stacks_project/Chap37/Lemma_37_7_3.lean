/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallyUnramified.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.InfinitesimalNeighbourhood.UniversalFirstOrder
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.InfinitesimalNeighbourhood
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 37.7.3 (1): an immersion of schemes is formally unramified. -/

/- Lemma 37.7.3 (2): the first infinitesimal neighbourhood of an immersion is its
universal first-order thickening over the ambient scheme. -/

/- Lemma 37.7.3 (3): the ambient conormal sheaf of an immersion agrees, via the canonical
comparison isomorphism, with its conormal sheaf in the first infinitesimal neighbourhood. -/

