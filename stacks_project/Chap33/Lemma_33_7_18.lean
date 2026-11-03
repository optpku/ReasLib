/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.ConnectedComponents.Descent
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Comparison

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

section Action

variable (k ksep : Type u) [Field k] [Field ksep] [Algebra k ksep] [IsSepClosure k ksep]
variable {X : AlgebraicGeometry.Scheme.{u}}
  (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of k))

/- Lemma 33.7.18 (action): the opposite Galois group acts canonically on the connected
components of the separable-closure base change. -/

end Action

/- Lemma 33.7.18 (1): a connected component of a separable-closure base change is fixed by the
opposite Galois action exactly when it descends from a geometrically connected component. -/

/- Lemma 33.7.18 (2a): the comparison map on connected components attached to an explicit
embedding of separable closures is bijective. -/

/- Lemma 33.7.18 (2b): the comparison map intertwines the Galois actions through restriction
along the chosen embedding of separable closures. -/

