/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.PseudoCoherent.TensorPushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.CohomologyBaseChange.TensorPushforward

/-!
# Pseudo-coherent tensor pushforward and arbitrary base change

Along a finite-presentation morphism of algebraic spaces, the derived pushforward of a
pseudo-coherent object tensored with a bounded-above, degreewise finitely presented,
relatively flat complex with degreewise proper support is pseudo-coherent. Its formation
commutes with arbitrary base change.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Limits
open CategoryTheory.DerivedCategory TopologicalSpace

universe u

/- Lemma 75.25.3: the tensor pushforward is pseudo-coherent under the finite-presentation,
relative-flatness, boundedness-above, and degreewise proper-support hypotheses. -/

/- Finite presentation gives quasi-compactness and quasi-separatedness of the morphism.
Pseudo-coherence gives quasi-coherent cohomology, and degreewise finite presentation gives
degreewise quasi-coherence. Thus the following general theorem supplies the arbitrary
base-change assertion under the hypotheses above, with derived pullback of E and ordinary
termwise pullback of G. -/

