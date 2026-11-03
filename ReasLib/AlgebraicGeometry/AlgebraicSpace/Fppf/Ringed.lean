/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.CategoryTheory.Sites.Over.SheafCompose
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AtlasRinged
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sites.ModuleSheafification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fppf.Comparison

/-!
# Fppf ringed site and ringed comparisons `ε_X`, `a_X`

The structure sheaf on `(Spaces/X)_fppf` has the same underlying presheaf
`U ↦ Γ(U, 𝒪_U)` as the big étale structure sheaf. The identity functor of
`Over X` enhances `ε_X` to a morphism of ringed sites, and
`a_X = π_X ∘ ε_X` is the composite with `Etale.Atlas.etalePiRingedHom`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open AlgebraicGeometry.AlgebraicSpace.Fppf

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Fppf

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Fppf

end

end
