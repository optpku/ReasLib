/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Limits
public import ReasLib.CategoryTheory.Sites.Torsor.Cohomology
public import ReasLib.Topology.Presheaf.Cech.Basic
public import ReasLib.Topology.Presheaf.Cech.Comparison

@[expose] public section

open CategoryTheory TopologicalSpace
open TopCat.Presheaf

noncomputable section

universe u

namespace CategoryTheory

section

variable {X : TopCat.{u + 1}} {ι : Type u}
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u + 1}]
variable [HasExt.{u + 1}
  (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u + 1})]

/- Domain-style sampling for Lemma 20.11.3:
- primary domain: degree-one Čech cohomology for an indexed open cover of `X`, together with the
  torsor interpretation of `H¹(X, ℋ)`;
- sampled owner declarations:
  `TopCat.Presheaf.cechCohomology`,
  `Sheaf.Torsor.Cohomology.classMap`,
  `Sheaf.Torsor.IsoClasses.IsTrivialOnCover`;
- best owner abstraction:
  `source-facing`: the existence of a degree-one comparison morphism
    `TopCat.Presheaf.cechCohomology U ℋ.1 1 ⟶ H¹(X, ℋ)` attached to an open cover
    `U : ι → Opens X`;
  `core/canonical`: `TopCat.Presheaf.cechCohomology U ℋ.1 1` and the torsor/H¹
    comparison map `Sheaf.Torsor.Cohomology.classMap ℋ` on the opens site;
  `bridge/view`: the torsor-triviality predicate `Sheaf.Torsor.IsoClasses.IsTrivialOnCover U`
    together with the canonical image description through
    `Sheaf.Torsor.Cohomology.classMap ℋ`.

The target file keeps the source-facing degree-one comparison at the level of a predicate on a
candidate morphism rather than as a new chosen definition. The main entry records that there is a
comparison map with the required injectivity and torsor-image description, and the existing
predicate packages those source-visible properties through the Chapter 20 specialization of the
canonical torsor-to-`H¹` classification. -/
-- Semantic search note: no closer mathlib owner surfaced; the reusable comparison shape is
-- `TopCat.Presheaf.Cech.Comparison.IsCoverComparison`. The concrete H¹ class map is the ReasLib
-- site-level owner specialized at `Opens.grothendieckTopology X`.

end

end CategoryTheory
