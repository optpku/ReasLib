/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.QuasiProjective.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.QuasiProjective.Coproduct
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.QuasiProjective.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.QuasiProjective.Over
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.QuasiProjective.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiAffine.Ample
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 37.49.2 (1): base change along `g : S' ⟶ S` gives a functor from
quasi-projective schemes over `S` to quasi-projective schemes over `S'`. -/

/- Lemma 37.49.2 (2): a composite of quasi-projective scheme morphisms is quasi-projective
when the base admits an ample invertible module. -/

/- Lemma 37.49.2 (3): the structural morphism from the fibre product of two quasi-projective
schemes over a base with an ample invertible module is quasi-projective. -/

/- Lemma 37.49.2 (4): the morphism induced from a finite coproduct of quasi-projective
schemes over a base with an ample invertible module is quasi-projective. -/

/- Lemma 37.49.2 (5): every projective morphism is quasi-projective. -/

/- Lemma 37.49.2 (6): every finite-type quasi-affine morphism is quasi-projective. -/

/- Lemma 37.49.2 (7): every separated quasi-finite morphism is quasi-projective. -/

/- Lemma 37.49.2 (8): every quasi-compact immersion is quasi-projective. -/

