/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Big
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open scoped MorphismOfTopoiIn

universe u

/- Lemma 34.6.10 (1): big-syntomic postcomposition is cocontinuous. -/

/- Lemma 34.6.10 (2): big-syntomic postcomposition is continuous. -/

/- Lemma 34.6.10 (3): big-syntomic postcomposition is left adjoint to pullback. -/
@[stacks 04HD] #check
  (AlgebraicGeometry.Scheme.Syntomic.Big.mapPullbackAdjunction :
    ∀ {S T : AlgebraicGeometry.Scheme.{u}} (f : T ⟶ S),
      AlgebraicGeometry.Scheme.Syntomic.Big.map f ⊣
        AlgebraicGeometry.Scheme.Syntomic.Big.pullback f)

/- Lemma 34.6.10 (4): big-syntomic pullback is continuous. -/

/- Lemma 34.6.10 (5): the cocontinuous and continuous-right-adjoint presentations have
the same direct image. -/

/- Lemma 34.6.10 (6): inverse image is evaluated by postcomposition on slice objects. -/

/- Lemma 34.6.10 (7): continuous direct image is evaluated on the pullback slice object. -/

/- Lemma 34.6.10 (8): lower shriek is left adjoint to the bundled inverse image. -/

/- Lemma 34.6.10 (9): lower shriek preserves pullbacks. -/

/- Lemma 34.6.10 (10): lower shriek preserves equalizers. -/

