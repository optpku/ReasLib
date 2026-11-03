/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Pushout.Gluing.Flat
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Pushout.Gluing

/- Lemma 37.14.6 (1): a scheme obtained by pushout gluing is locally of finite type over
`pushout i f` exactly when both components are locally of finite type. -/

/- Lemma 37.14.6 (2): a scheme obtained by pushout gluing is flat over `pushout i f`
exactly when both components are flat. -/

/- Lemma 37.14.6 (3): a scheme obtained by pushout gluing is flat and locally of finite
presentation exactly when both components have these two properties. -/

/- Lemma 37.14.6 (4): a scheme obtained by pushout gluing is smooth over `pushout i f`
exactly when both components are smooth. -/

/- Lemma 37.14.6 (5): a scheme obtained by pushout gluing is étale over `pushout i f`
exactly when both components are étale. -/

/- Lemma 37.14.6 (6): on a scheme flat over `pushout i f`, the counit from gluing its two
base changes back to the original scheme is an isomorphism. -/

/- Lemma 37.14.6 (7): the restricted gluing and base-change functors form the specified
adjunction between componentwise-flat triples and schemes flat over the pushout. -/

/- Lemma 37.14.6 (7): every component of the unit of the restricted adjunction is an
isomorphism. -/

/- Lemma 37.14.6 (7): every component of the counit of the restricted adjunction is an
isomorphism. -/

/- Lemma 37.14.6 (7): restricted base change is an equivalence from schemes flat over the
pushout to compatible triples whose two components are flat. -/

/- Lemma 37.14.6 (7): restricted gluing is the specified quasi-inverse equivalence to
restricted base change. -/

end AlgebraicGeometry.Scheme.Pushout.Gluing
