/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pushout.Gluing.MorphismProperties
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pushout.Gluing.Flat
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Pushout.Gluing
open AlgebraicGeometry.AlgebraicSpace.PushoutAlongThickening
open CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 81.6.7 (1): an algebraic space obtained by pushout gluing is locally of
finite type over `pushout i f` exactly when both components are locally of finite
type. -/

/- Lemma 81.6.7 (2): an algebraic space obtained by pushout gluing is flat over
`pushout i f` exactly when both components are flat. -/

/- Lemma 81.6.7 (3): an algebraic space obtained by pushout gluing is flat and
locally of finite presentation exactly when both components have these two
properties. -/

/- Lemma 81.6.7 (4): an algebraic space obtained by pushout gluing is smooth over
`pushout i f` exactly when both components are smooth. -/

/- Lemma 81.6.7 (5): an algebraic space obtained by pushout gluing is étale over
`pushout i f` exactly when both components are étale. -/

/- Lemma 81.6.7 (6): on an algebraic space flat over `pushout i f`, the counit
from gluing its two base changes back to the original algebraic space is an
isomorphism. -/

/- Lemma 81.6.7 (7): the restricted gluing and base-change functors form the
specified adjunction between componentwise-flat triples and algebraic spaces
flat over the pushout. -/

/- Lemma 81.6.7 (8): every component of the unit of the restricted adjunction is
an isomorphism. -/

/- Lemma 81.6.7 (9): every component of the counit of the restricted adjunction
is an isomorphism. -/

/- Lemma 81.6.7 (10): restricted base change is an equivalence from algebraic
spaces flat over the pushout to compatible triples whose two components are
flat. -/

/- Lemma 81.6.7 (11): restricted gluing is the specified quasi-inverse
equivalence to restricted base change. -/

