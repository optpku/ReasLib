/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.SourceSection
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FirstOrder
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Difference
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Differentials.Pullback
public import ReasLib.CategoryTheory.Subobject.Invariant

/-!
# Infinitesimal source sections and differential parameters

Source sections restricting to the identity along a first-order thickening are
related to linear maps from pulled-back relative differentials to the conormal sheaf.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.AlgebraicSpace hiding Hom

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

variable {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
variable {U₀ : AlgebraicSpace S} (ι : U₀ ⟶ G.U.left)

/-- The restricted arrow space `R₀ = s⁻¹(U₀)`, as the pullback of `s` along `ι`. -/
def arrowRestrict : AlgebraicSpace S :=
  pullback ι G.s.left

/-- The restricted source map `s₀ : R₀ ⟶ U₀`. -/
def sourceRestrict : arrowRestrict G ι ⟶ U₀ :=
  pullback.fst ι G.s.left

/-- The closed immersion `R₀ ⊂ R`. -/
def arrowι : arrowRestrict G ι ⟶ G.R.left :=
  pullback.snd ι G.s.left

end AlgebraicGeometry.GroupoidAlgebraicSpace
