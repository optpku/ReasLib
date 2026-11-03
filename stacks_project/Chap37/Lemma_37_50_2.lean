/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Coproduct
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Over
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe u

/- Lemma 37.50.2 (1): base change along `g : S' ⟶ S` gives a functor from projective
schemes over `S` to projective schemes over `S'`. -/

/- Lemma 37.50.2 (2): a composite of projective scheme morphisms is projective. -/

/- Lemma 37.50.2 (3): the structural morphism from the fibre product of two projective
schemes over the same base is projective. -/

/- Lemma 37.50.2 (4): over a base admitting an ample invertible module, the morphism
induced from a finite coproduct of projective schemes is projective. -/

/- Lemma 37.50.2 (5): every finite morphism of schemes is projective. -/

