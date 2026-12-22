/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Grothendieck
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import ReasLib.CategoryTheory.Sites.Cohomology.Map
public import ReasLib.Topology.Sheaves.Pullback.Composition
public import ReasLib.CategoryTheory.Functor.Exactness.Additive
public import ReasLib.Topology.Sheaves.Abelian
public import ReasLib.Topology.Sheaves.Pullback.FreeAbelianYoneda
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import Mathlib.Topology.Constructible
public import Mathlib.Topology.NhdsKer
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import ReasLib.Topology.CompactOpen.Difference
public import ReasLib.Topology.Category.TopCat.StableSubset
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of differences of directed compact-open intersections

All stage differences `U \ E` are modeled as opens of the single complement space `Eᶜ`.
Consequently, their transition maps are ordinary cohomology restriction maps for one fixed
coefficient sheaf.  The comparison target is the direct restriction of the original sheaf to
`W \ E`; pullback composition supplies the canonical coefficient comparison.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Topology
open CategoryTheory.Limits

noncomputable section

universe u

namespace TopCat.Sheaf.Cohomology.CompactOpen.Difference

variable {X : TopCat.{u}}

/-- The restriction of `F` to the fixed complement subspace `Eᶜ`. -/
@[stacks 0A3D "coefficient sheaf on the fixed complement"]
abbrev complementSheaf (E : Set X) (F : X.Sheaf AddCommGrpCat.{u}) :
    (TopCat.subsetSpace Eᶜ).Sheaf AddCommGrpCat.{u} :=
  (TopCat.Sheaf.pullback AddCommGrpCat.{u} (TopCat.subsetInclusion Eᶜ)).obj F

end TopCat.Sheaf.Cohomology.CompactOpen.Difference
