/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Boundary
public import ReasLib.Algebra.Homology.CochainComplex.Bifunctor.Cohomology
import StacksCheckRecall

@[expose] public section

open CategoryTheory

/-
Lemma 20.25.4 (07MC): the two boundary maps associated to compatible pairings of short exact
sequences agree up to the Koszul sign `(-1)^(n + 1)`.

In the source, the preceding Cech-comparison hypotheses construct the two cohomology products and
show that they descend from the chain-level pairings.  The reusable owner records exactly this
interface through the explicit morphisms `cup₁`, `cup₃` and the propositions
`HomologicalComplex.CohomologyCup.IsInducedTo`; it does not install a chosen cup product as a
typeclass.  The heterogeneous companion
`HomologicalComplex.CohomologyCup.Bifunctor.boundary` keeps the coefficient bifunctor explicit,
which is the source-faithful route for `ModuleCat.TensorProduct` across universes.  The Cech
agreement hypotheses remain upstream data for a topological specialization; they are not silently
replaced by an arbitrary Cartesian monoidal structure on `AddCommGrpCat`.
-/

/- The same boundary API with an explicit heterogeneous coefficient bifunctor `T`. -/

end
