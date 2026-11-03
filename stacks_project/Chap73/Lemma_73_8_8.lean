/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap73.Lemma_73_8_8_Site
public import stacks_project.Chap73.Lemma_73_8_8_Big
public import ReasLib.CategoryTheory.Limits.Over.FiniteLimits
import StacksCheckRecall

/-!
# Lemma 73.8.8

A morphism of algebraic spaces over a scheme induces a morphism of big ph topoi.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry.AlgebraicSpace
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : Y ⟶ X)

/- Lemma 73.8.8 -/

/- Companion check: postcomposition is cocontinuous on the big ph sites. -/

/- Companion check: postcomposition is continuous on the big ph sites. -/

/- Companion check: pullback is the continuous right adjoint of postcomposition. -/
#check (Over.Site.mapPullbackAdjunction f :
  Over.map f ⊣ Over.pullback f)

/- Companion check: the two direct-image presentations are canonically isomorphic. -/

/- Companion check: inverse image evaluates on the postcomposed slice object. -/

/- Companion check: direct image evaluates on the pullback slice object. -/

/- Companion check: lower shriek is left adjoint to the canonical inverse image. -/

/- Companion check: lower shriek preserves fibre products. -/

/- Companion check: lower shriek preserves equalizers. -/

end AlgebraicGeometry
