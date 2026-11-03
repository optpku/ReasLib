/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.OpenSubschemes
import StacksCheckRecall

@[expose] public section

open scoped AlgebraicGeometry

#check (AlgebraicGeometry.HasIsomorphicNonemptyOpenSubschemes :
  AlgebraicGeometry.Scheme → AlgebraicGeometry.Scheme → Prop)

#check (AlgebraicGeometry.HasIsomorphicNonemptyOpenSubschemesOver :
  ∀ (S X Y : AlgebraicGeometry.Scheme) [X.Over S] [Y.Over S], Prop)

/- Lemma 29.49.12 (1): irreducible schemes are birational if and only if they have isomorphic
nonempty open subschemes. -/

/- Lemma 29.49.12 (2): irreducible schemes over `S` are birational over `S` if and only if they
have nonempty open subschemes that are isomorphic over `S`. -/

