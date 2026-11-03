/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.EtaleLocal
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 35.32.5 (1): an étale-local-on-source-and-target property holds for `f` exactly
when it holds on a suitable étale square around every point of the source. -/

/- Lemma 35.32.5 (2): an étale-local-on-source-and-target property holds for `f` exactly
when it holds on the top map of every commutative square with étale vertical maps. -/

/- Lemma 35.32.5 (3): an étale-local-on-source-and-target property holds for `f` exactly
when it holds on the top map of some étale square whose left vertical map is surjective. -/

/- Lemma 35.32.5 (4): an étale-local-on-source-and-target property holds for `f` exactly
when it holds after base change along every member of some étale cover of the target. -/

/- Lemma 35.32.5 (5): an étale-local-on-source-and-target property holds for `f` exactly
when every member of some étale cover of the source has property `P` after composition with
`f`. -/

/- Lemma 35.32.5 (6): an étale-local-on-source-and-target property holds for `f` exactly
when, after some étale cover of the target, each base change admits an étale source cover on
whose composites to the target-cover member property `P` holds. -/

