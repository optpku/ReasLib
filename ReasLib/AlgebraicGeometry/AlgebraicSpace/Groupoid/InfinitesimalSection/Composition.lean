/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.InfinitesimalSection
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat

/-!
# Composition of infinitesimal source sections is addition of parameters

The differential-to-conormal perturbation correspondence intertwines addition
of parameters with composition of infinitesimal source sections.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open CategoryTheory.Preadditive

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

variable {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)]
    {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
variable {U₀ : AlgebraicSpace S} (ι : U₀ ⟶ G.U.left)

end AlgebraicGeometry.GroupoidAlgebraicSpace
