/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.GaloisCohomology
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Action.ModuleCat
open CategoryTheory.Functor
open CategoryTheory.Functor.RightDerived
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Etale

/- Lemma 59.59.2 (1): Derived global sections of an abelian étale sheaf over a field spectrum are
canonically isomorphic to total derived invariants of its identified Galois stalk module. -/

/- Lemma 59.59.2 (2): Degree-zero étale cohomology is canonically isomorphic to the abelian group of
invariants of the identified Galois stalk module. -/

/- Lemma 59.59.2 (3): Étale cohomology over a field spectrum is isomorphic in every nonnegative degree
to continuous cohomology of the identified discrete Galois stalk module. -/

end AlgebraicGeometry.Scheme.Etale
