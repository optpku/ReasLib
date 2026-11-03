/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Ph.Stability
import StacksCheckRecall

/-!
# Stability of ph covering families of algebraic spaces

Ph covering families of algebraic spaces are stable under singleton
isomorphisms, dependent composition, and slice base change along an arbitrary
morphism.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 73.8.4 (1): a singleton isomorphism is a ph covering. -/

/- Lemma 73.8.4 (2): dependent composites of ph coverings are ph coverings. -/

/- Lemma 73.8.4 (3): ph coverings are stable under arbitrary base change. -/

end AlgebraicGeometry.AlgebraicSpace
