/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.DerivedInvariants
public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Effaceable

/-!
# Acyclic ambient embeddings for continuous group cohomology

Positive-degree invariants-derived functors are effaced by the existing
functorial injective embedding in all discrete continuous modules. These results
do not assert acyclicity of an associated étale sheaf of such an injective.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat

noncomputable section

universe u v

namespace AmbientDiscreteCohomology

variable (Λ : Type u) [CommRing Λ]
variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

end AmbientDiscreteCohomology
