/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Locus
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory Limits

universe u

/- Lemma 29.30.12: for a locally finite-type morphism, the closed-fiber complete-intersection
locus commutes with arbitrary base change. If the morphism is flat and locally finitely presented,
the same is true of its open syntomic locus. -/

