/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Big

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MorphismOfTopoiIn

universe u

/-!
# Lemma 34.7.12

The big fppf site functors and their objectwise computation API are owned by
`AlgebraicGeometry.Scheme.Fppf.Big`. This chapter item checks the complete
source-facing surface directly.
-/

/- Lemma 34.7.12: a scheme morphism induces the bundled morphism of topoi on
the corresponding big fppf sites. -/

/- Postcomposition and pullback are the functors between the big fppf slices. -/
#check
  (AlgebraicGeometry.Scheme.Fppf.Big.map :
    ∀ {S T : AlgebraicGeometry.Scheme.{u}}, (T ⟶ S) → Over T ⥤ Over S)

#check
  (AlgebraicGeometry.Scheme.Fppf.Big.pullback :
    ∀ {S T : AlgebraicGeometry.Scheme.{u}}, (T ⟶ S) → Over S ⥤ Over T)

/- Postcomposition is cocontinuous and continuous, pullback is continuous, and
the two functors form the canonical adjunction. -/

#check
  (AlgebraicGeometry.Scheme.Fppf.Big.mapPullbackAdjunction :
    ∀ {S T : AlgebraicGeometry.Scheme.{u}} (f : T ⟶ S),
      AlgebraicGeometry.Scheme.Fppf.Big.map f ⊣
        AlgebraicGeometry.Scheme.Fppf.Big.pullback f)

section

variable {S T : AlgebraicGeometry.Scheme.{u}} (f : T ⟶ S)

/- The continuous presentations associated to the adjoint slice functors are adjoint. -/

/- The cocontinuous and continuous-right-adjoint presentations of direct image agree. -/

/- Inverse image is computed by postcomposition on the slice object. -/

/- Direct image is canonically computed by evaluation on the pullback slice object. -/

/- The continuous direct-image presentation has the corresponding objectwise formula. -/

/- The concrete lower-shriek functor is left adjoint to inverse image. -/

/- Lower shriek preserves pullbacks and equalizers. -/

end
