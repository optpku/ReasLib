/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Definition

/-!
# Views of maps of Cartan--Eilenberg resolutions

A map of Cartan--Eilenberg resolutions induces maps on its columns, rows, bidegree terms,
horizontal cycles, horizontal images, and horizontal homology.  This file records those views
and their component, identity, and composition API.
-/

@[expose] public section

open CategoryTheory ComplexShape HomologicalComplex₂

noncomputable section

universe v u

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K L M : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}
variable {N : CartanEilenbergResolution M}

/-- The column map in horizontal degree `p`. -/
@[stacks 015J "column of a Cartan-Eilenberg resolution map"]
abbrev column (f : Map I J) (p : ℤ) : I.column p ⟶ J.column p :=
  f.hom.f p

/-- The row map in vertical degree `q`. -/
@[stacks 015J "row of a Cartan-Eilenberg resolution map"]
abbrev row (f : Map I J) (q : ℤ) : I.row q ⟶ J.row q :=
  ((flipFunctor A (up ℤ) (up ℤ)).map f.hom).f q

/-- The map on the bidegree `(p, q)` term. -/
@[stacks 015J "bidegree component of a Cartan-Eilenberg resolution map"]
abbrev term (f : Map I J) (p q : ℤ) : I.term p q ⟶ J.term p q :=
  (f.hom.f p).f q

/-- The induced map between the horizontal cycles columns. -/
@[stacks 015J "cycles-column map of a Cartan-Eilenberg resolution map"]
noncomputable abbrev cyclesColumn (f : Map I J) (p : ℤ) :
    I.cyclesColumn p ⟶ J.cyclesColumn p :=
  HomologicalComplex.cyclesMap f.hom p

/-- The induced map between the horizontal differential-image columns. -/
@[stacks 015J "image-column map of a Cartan-Eilenberg resolution map"]
noncomputable abbrev imageColumn (f : Map I J) (p : ℤ) :
    I.imageColumn p ⟶ J.imageColumn p :=
  HomologicalComplex.imageMap f.hom p (p + 1)

/-- The induced map between the horizontal-homology columns. -/
@[stacks 015J "homology-column map of a Cartan-Eilenberg resolution map"]
noncomputable abbrev homologyColumn (f : Map I J) (p : ℤ) :
    I.homologyColumn p ⟶ J.homologyColumn p :=
  HomologicalComplex.homologyMap f.hom p

end CochainComplex.CartanEilenbergResolution.Map
