/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.GroupoidsOver.AssociatedStructureSheaf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.StructureSheaf
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Projection

/-!
# Associated-site comparison of module presheaves

A presheaf of `𝒪_𝒳`-modules on a category fibred in groupoids may be viewed
on each associated ringed site `(𝒳_τ, 𝒪_𝒳)` by identity-on-Γ restriction of
scalars. Quasi-coherence in the sense of `SheafOfModules.IsQuasicoherent` is
then a property of that transported sheaf.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

variable (X : GroupoidsOver S)

end AlgebraicGeometry.GroupoidsOver
