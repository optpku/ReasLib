/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint

/-!
# Points of the small pro-étale site

A geometric point of `S` determines a point of the small pro-étale site `S.ProEt`,
whose fibre is the coyoneda fibre of the structure morphism. Stalks of
presheaves are the corresponding presheaf fibres.
-/

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme.GeometricPoint

variable {S : Scheme.{u}}

/-- The category of pro-étale neighbourhoods of a geometric point, as the
category of elements of the coyoneda fibre of its structure morphism on
`S.ProEt`. -/
abbrev ProetaleNeighborhood (s : GeometricPoint S) :=
  (ProEt.forget S ⋙ coyoneda.obj (op (Over.mk s.hom))).Elements

namespace ProetaleNeighborhood

/-- The object of the small pro-étale site underlying a pro-étale neighbourhood. -/
abbrev toProEt {s : GeometricPoint S} (U : ProetaleNeighborhood s) : S.ProEt :=
  U.1

/-- The chosen lift of a geometric point to a pro-étale neighbourhood. -/
abbrev lift {s : GeometricPoint S} (U : ProetaleNeighborhood s) :
    Spec (.of s.K) ⟶ U.toProEt.left :=
  U.2.left

/-- Construct a pro-étale neighbourhood from a weakly étale scheme over `S` and a
lift of the geometric point. -/
def of {s : GeometricPoint S} (U : S.ProEt)
    (u : Spec (.of s.K) ⟶ U.left) (hu : u ≫ U.hom = s.hom) :
    ProetaleNeighborhood s :=
  Functor.elementsMk _ U (Over.homMk u hu)

/-- A morphism of pro-étale neighbourhoods is a morphism in the category of
elements, hence an `S`-morphism preserving the chosen lifts. -/
abbrev Hom {s : GeometricPoint S} (V U : ProetaleNeighborhood s) :=
  V ⟶ U

namespace Hom

/-- The pro-étale morphism underlying a morphism of pro-étale neighbourhoods. -/
abbrev toProEtHom {s : GeometricPoint S} {V U : ProetaleNeighborhood s}
    (f : Hom V U) : V.toProEt ⟶ U.toProEt :=
  f.val

/-- The scheme morphism underlying a morphism of pro-étale neighbourhoods. -/
abbrev schemeHom {s : GeometricPoint S} {V U : ProetaleNeighborhood s}
    (f : Hom V U) : V.toProEt.left ⟶ U.toProEt.left :=
  f.toProEtHom.left

end Hom

end ProetaleNeighborhood

end AlgebraicGeometry.Scheme.GeometricPoint

namespace AlgebraicGeometry.Scheme.ProEt

variable {S : Scheme.{u}}

end AlgebraicGeometry.Scheme.ProEt
