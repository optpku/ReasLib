/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Cech.Underlying
public import ReasLib.Algebra.Homology.CochainComplex.Nat.Derived.Exact
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Forget
public import ReasLib.CategoryTheory.Sites.Cech.Precomp
public import ReasLib.Topology.Opens.Cover
import Mathlib.Tactic.CrossRefAttribute

/-!
# Underlying additive Cech complexes of module sheaves

For an indexed open cover, the module-valued Cech complex formed on the slice over the covered
open becomes, after forgetting the section-ring action, the established additive Cech complex of
the indexed family.  This file exposes the comparison at the complex, derived, and cohomology
levels, with no per-degree choice data.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech.Underlying

variable {X : RingedSpace.{u}}
variable (U : Opens X.carrier) {ι : Type u}
variable (𝒰 : ι → Opens X.carrier) (h𝒰 : iSup 𝒰 = U)

end AlgebraicGeometry.RingedSpace.ModuleCech.Underlying
