/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.StructureSheaf

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

/- Lemma 36.32.5 (1): if the canonical map from every residue field to the global
sections of the corresponding fiber is bijective, then the canonical map
`𝒪_S ⟶ f_*𝒪_X` is an isomorphism. -/

/- Lemma 36.32.5 (2): the canonical structure-sheaf pushforward map remains an
isomorphism after every base change. -/

/- Lemma 36.32.5 (3): locally on the base, `Rf_*𝒪_X` is the biproduct of the
degree-zero structure sheaf and a perfect complex of Tor amplitude in `[1, ∞)`. -/

