/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Norm.Morphism
import StacksCheckRecall

/-!
# Lemma 31.17.3

Norms of morphisms between invertible modules.

@stack 0BCZ
-/

@[expose] public section

universe u

/- Lemma 31.17.3: A norm for a finite morphism sends each morphism of invertible modules to a
morphism between the corresponding normed representatives, and the induced residue-fiber map
vanishes exactly over the image of the original morphism's residue-fiber zero locus. -/

