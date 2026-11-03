/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Subobject.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists.Psi
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Triple

/-!
# Degreewise kernels of closed subspaces of relative Proj

A closed subspace `i : Z ⟶ underline{Proj}_X(𝒜)` determines the canonical
degree-`d` map `𝒜_d ⟶ π_* ((i_* 𝒪_Z)(d))`, obtained from `CanonicalTwists.psi`
by adjunction, restriction along `i`, and pushforward composition. Its kernel
is the homogeneous piece of the ideal cutting out `Z`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

variable {Z : AlgebraicSpace S} 

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
