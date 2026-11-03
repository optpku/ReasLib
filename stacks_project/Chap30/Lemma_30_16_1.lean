/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Proper
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

/- Lemma 30.16.1 (1): the section ring of an ample invertible module on a proper scheme over a
Noetherian affine base is a finite-type algebra over the base ring. -/

/- Lemma 30.16.1 (2): a coherent module is an epimorphic image of a finite coproduct of
integral powers of an ample invertible module. -/

/- Lemma 30.16.1 (3): cohomology of a coherent module is finite over a Noetherian affine base
when the structure morphism is proper. -/

/- Lemma 30.16.1 (4): positive-degree cohomology of a coherent module twisted by sufficiently
large powers of an ample invertible module vanishes. -/

/- Lemma 30.16.1 (5): every lower truncation of the canonically acted-on twisted global
sections of a coherent module is finite over the section ring. -/

