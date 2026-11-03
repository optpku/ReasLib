/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.LocalMorphismProperty.Composition
import StacksCheckRecall

/-!
# Composition of local WAdm^count morphism properties

If `P` is a local property of morphisms of `WAdm^count` that is stable under
composition, then the equivalent conditions of Lemma 87.21.3 are stable under
composition of morphisms of locally countably indexed formal algebraic spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

universe u v

open AlgebraicGeometry.IsLocallyCountablyIndexed

/- Lemma 87.21.12: A composition-stable local property of morphisms of
countably indexed weakly admissible rings is preserved by composition of
morphisms of locally countably indexed formal algebraic spaces. -/

