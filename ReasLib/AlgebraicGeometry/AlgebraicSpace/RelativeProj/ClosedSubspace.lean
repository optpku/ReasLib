/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Map.ClosedImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.ClosedSubspace.Kernel

/-!
# Quotient presentations of closed subspaces of relative Proj

A closed subspace of `underline{Proj}_X(𝒜)` is presented as relative Proj of a
graded quotient `ℬ = 𝒜 / I` when the degreewise kernels of `𝒜 ⟶ ℬ` recover the
kernels of the canonical maps to `π_* ((i_* 𝒪_Z)(d))`, and the resulting
relative Proj is identified with `Z` as closed subspaces of `P`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.RelativeProjMap
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

variable {Z : AlgebraicSpace S} 
variable [IsClosedImmersion i]

namespace ClosedSubspaceQuotient

end ClosedSubspaceQuotient

namespace CanonicalClosedSubspaceQuotient

end CanonicalClosedSubspaceQuotient

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
