/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Logic.Equiv.Sum
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Quadruple

/-!
# Size-safe relative projective functors of algebraic spaces

The functor `F` of equivalence classes of relative projective quadruples is recorded as a
size-safe functor over the functor of points of the base algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj

/-- The object of `Over S` obtained by restricting a scheme over `S` to a Zariski open. -/
def openOver {S : Scheme.{u}} (T : Over S) (V : T.left.Opens) : Over S :=
  Over.mk (V.ι ≫ T.hom)

/-- The structure morphism of `openOver T V` is the open immersion followed by `T.hom`. -/
theorem openOver_hom {S : Scheme.{u}} (T : Over S) (V : T.left.Opens) :
    (openOver T V).hom = V.ι ≫ T.hom :=
  rfl

/-- The open immersion `openOver T V ⟶ T` in `Over S`. -/
def openOverι {S : Scheme.{u}} (T : Over S) (V : T.left.Opens) :
    openOver T V ⟶ T :=
  Over.homMk V.ι rfl

/-- The left component of `openOverι T V` is the open immersion of `V`. -/
theorem openOverι_left {S : Scheme.{u}} (T : Over S) (V : T.left.Opens) :
    (openOverι T V).left = V.ι :=
  rfl

/-- The underlying scheme of `openOver T V` is the open subscheme `V`. -/
theorem openOver_left {S : Scheme.{u}} (T : Over S) (V : T.left.Opens) :
    (openOver T V).left = V.toScheme :=
  rfl

/-- Quasi-compactness of an open of `T` is quasi-compactness of `openOver T V`. -/
instance openOver.instCompactSpace {S : Scheme.{u}} {T : Over S}
    (V : T.left.Opens) [CompactSpace V.toScheme] :
    CompactSpace (openOver T V).left :=
  inferInstanceAs (CompactSpace V.toScheme)

/-- The morphism of test schemes over `S` induced by an inclusion of Zariski opens. -/
def openOverιLE {S : Scheme.{u}} (T : Over S) {V W : T.left.Opens} (hle : V ≤ W) :
    openOver T V ⟶ openOver T W :=
  Over.homMk (T.left.homOfLE hle) (by
    change T.left.homOfLE hle ≫ (W.ι ≫ T.hom) = V.ι ≫ T.hom
    rw [← Category.assoc, Scheme.homOfLE_ι])

/-- `openOverιLE` is `T.left.homOfLE` as a morphism over `S`. -/
theorem openOverιLE_left {S : Scheme.{u}} (T : Over S) {V W : T.left.Opens}
    (hle : V ≤ W) :
    (openOverιLE T hle).left = T.left.homOfLE hle :=
  rfl

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
