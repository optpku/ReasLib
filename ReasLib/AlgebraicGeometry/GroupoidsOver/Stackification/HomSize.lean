/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.HomCodes
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Stackification.SmallCover
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Sheafification.Sites

/-!
# Small Hom codes on the big fppf site

The actual finite-type affine local basis supplies an original-universe site
containing the identity chart. Local arrows are encoded by genuine plus classes
on that small site, and completion arrows by products of their local codes.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Functor.StackificationConstruction
open CategoryTheory.Functor.StackificationConstruction.DescentCompletion
open AlgebraicGeometry.GroupoidsOver.Sheafification

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.Stackification

variable {S : Scheme.{u}} {X : Type (u + 1)} [Category.{u} X]
variable (p : X ⥤ Over S) (χ : p.Cleavage)

/-- The actual small finite-type affine local site over a fixed slice object. -/
def localSiteFunctor (U : Over S) : RelativeBasis U.left ⥤ Over U :=
  smallLocalToOver U.left ⋙ U.iteratedSliceBackward

instance localSiteFunctor_isContinuous (U : Over S) :
    (localSiteFunctor U).IsContinuous (relativeBasisTopology U.left)
      ((Scheme.fppfTopology.over S).over U) :=
  Functor.isContinuous_comp _ _ _ (Scheme.fppfTopology.over U.left) _

instance localSiteFunctor_isCocontinuous (U : Over S) :
    (localSiteFunctor U).IsCocontinuous (relativeBasisTopology U.left)
      ((Scheme.fppfTopology.over S).over U) :=
  isCocontinuous_comp _ _ _ (Scheme.fppfTopology.over U.left)

end AlgebraicGeometry.GroupoidsOver.Stackification
