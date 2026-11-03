/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ProperFieldExtension
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open CategoryTheory.Sheaf

universe u

/- Lemma 59.92.1: if `K / k` is an extension of separably closed fields, `f : X ⟶ Spec k`
is proper, and `F` is a torsion abelian sheaf on `X` étale, then the canonical map
`etaleCohomologyRestrict (FieldExtension.toSource k K f) F q` is an isomorphism
for every `q : ℕ`. -/

end
