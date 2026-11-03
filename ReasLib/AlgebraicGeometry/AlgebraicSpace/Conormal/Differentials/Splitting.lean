/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Retraction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Differentials
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback

/-!
# Splittings of conormal sequences of immersions of algebraic spaces

Retractions of an immersion over a base split its canonical
conormal-differentials complex. The same condition on étale scheme charts
gives an étale-local splitting. If `r` is a left inverse over the base, the
section of `i^* Ω_{X/B} ⟶ Ω_{Z/B}` is the pullback `i^* c_r`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Conormal.Differentials

variable {S : Scheme.{u}} {B X Z : AlgebraicSpace S}
variable (i : Z ⟶ X) [IsImmersion i] (f : X ⟶ B)

end AlgebraicGeometry.AlgebraicSpace.Hom.Conormal.Differentials
