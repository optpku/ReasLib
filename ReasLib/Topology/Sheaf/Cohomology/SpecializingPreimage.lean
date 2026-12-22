/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Spectral.Hom
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Grothendieck
public import ReasLib.Topology.Category.TopCat.Subset
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import ReasLib.CategoryTheory.Sites.Cohomology.Map
public import ReasLib.Topology.Sheaves.Pullback.Composition
public import ReasLib.CategoryTheory.Functor.Exactness.Additive
public import ReasLib.Topology.Sheaves.Abelian
public import ReasLib.Topology.Sheaves.Pullback.FreeAbelianYoneda
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology over the inverse image of a specializing locus

For a continuous map `f : X ⟶ Y` and `y : Y`, this leaf owns the canonical comparison from
the filtered colimit of `H^p(f⁻¹U, F)` over open neighbourhoods `U` of `y` to the cohomology
of `F` restricted to `f⁻¹(nhdsKer {y})`.

The comparison exists without spectral hypotheses. Spectrality is used only to prove that it is
an isomorphism.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace TopCat.Sheaf.Cohomology.SpecializingPreimage

variable {X Y : TopCat.{u}}

/-- The inverse image of the set of points specializing to `y`. -/
@[stacks 0A3E "inverse image of a specializing locus"]
abbrev locus (f : X ⟶ Y) (y : Y) : Set X :=
  f ⁻¹' nhdsKer ({y} : Set Y)

end TopCat.Sheaf.Cohomology.SpecializingPreimage

/- Audit the explicit comparison data. -/
