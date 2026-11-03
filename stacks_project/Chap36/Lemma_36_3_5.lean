/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Affine
import stacks_project.Chap36.«36_3_5_1»

open AlgebraicGeometry CategoryTheory

universe u

section

variable (A : CommRingCat.{u})

/- Lemma 36.3.5 (1): for `X = Spec A`, the comparison
`D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` is a triangulated equivalence. -/

/- Lemma 36.3.5 (2): for `X = Spec A`, derived global sections
`RΓ(X, -) : D_QCoh(𝒪_X) ⥤ D(A)` are a triangulated equivalence. -/

/- Lemma 36.3.5 (3): for `X = Spec A`, the derived tilde functor
`D(A) ⥤ D(QCoh(𝒪_X))` is a triangulated equivalence. -/

/- Lemma 36.3.5 (4): for `E : D_QCoh(𝒪_X)`, the object `H⁰(X, E)` is isomorphic
to the global sections of the cohomology sheaf `H⁰(E)`. -/

end
