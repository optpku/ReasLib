/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fppf.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fppf.Big

/-!
# Lemma 73.7.8

A morphism of algebraic spaces over a scheme induces a morphism of big fppf
topoi.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Fppf.Big
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : Y ⟶ X)

/- Lemma 73.7.8 -/

/- Postcomposition and pullback are the functors between the big fppf slices. -/
#check (Over.map f : Over Y ⥤ Over X)

#check (Over.pullback f : Over X ⥤ Over Y)

/- Postcomposition is cocontinuous and continuous, pullback is continuous, and
the two functors form the canonical adjunction. -/

#check
  (Over.mapPullbackAdj f : Over.map f ⊣ Over.pullback f)

/- The continuous presentations associated to the adjoint slice functors are adjoint. -/

/- The cocontinuous and continuous-right-adjoint presentations of direct image agree. -/

/- Inverse image is computed by postcomposition on the slice object. -/

/- Direct image is canonically computed by evaluation on the pullback slice object. -/

/- The continuous direct-image presentation has the corresponding objectwise formula. -/

/- The concrete lower-shriek functor is left adjoint to inverse image. -/

/- Lower shriek preserves pullbacks and equalizers. -/

end

end AlgebraicGeometry
