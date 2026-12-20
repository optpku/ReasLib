/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Views
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Rows
public import ReasLib.Algebra.Homology.HomologicalComplex.Image

/-!
# Rowwise views of Cartan--Eilenberg resolution maps

A resolution map induces maps on the cycles, differential images, and homology of every row.
These constructions depend only on the underlying row map; no functorial choice of auxiliary
resolutions is imposed.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex₂

noncomputable section

universe v u

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K L M : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}
variable {N : CartanEilenbergResolution M}

/-- The map on horizontal cycles in bidegree `(p, q)` induced by a resolution map. -/
@[stacks 015J "row-cycles map of a Cartan-Eilenberg resolution map"]
noncomputable abbrev cyclesRow (f : Map I J) (q p : ℤ) :
    Row.cycles I q p ⟶ Row.cycles J q p :=
  HomologicalComplex.cyclesMap (row f q) p

/-- The map on horizontal differential images in bidegree `(p, q)` induced by a resolution map. -/
@[stacks 015J "row-image map of a Cartan-Eilenberg resolution map"]
noncomputable abbrev imageRow (f : Map I J) (q p : ℤ) :
    Row.image I q p ⟶ Row.image J q p :=
  HomologicalComplex.imageMap (row f q) p (p + 1)

/-- The map on horizontal homology in bidegree `(p, q)` induced by a resolution map. -/
@[stacks 015J "row-homology map of a Cartan-Eilenberg resolution map"]
noncomputable abbrev homologyRow (f : Map I J) (q p : ℤ) :
    Row.homology I q p ⟶ Row.homology J q p :=
  HomologicalComplex.homologyMap (row f q) p

end CochainComplex.CartanEilenbergResolution.Map
