/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Maps of Cartan--Eilenberg resolutions

This file owns the data of a map of Cartan--Eilenberg resolutions, together with its identity,
composition, and source-complex API.  Views of such a map on columns, rows, and homology objects
are kept in `CartanEilenberg.Map.Views`.
-/

@[expose] public section

open CategoryTheory ComplexShape HomologicalComplex₂

noncomputable section

universe v u

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K L M : CochainComplex.Plus A}

/-- A map between Cartan--Eilenberg resolutions.

The map of source cochain complexes and the map of resolving double complexes are required to
commute with the augmentations.  No derived functor or spectral sequence is part of this data. -/
@[stacks 015J "map of Cartan-Eilenberg resolutions"]
structure Map (I : CartanEilenbergResolution K) (J : CartanEilenbergResolution L) where
  /-- The map between the source cochain complexes. -/
  base : K ⟶ L
  /-- The map between the resolving double complexes. -/
  hom : I.bicomplex ⟶ J.bicomplex
  /-- The source and double-complex maps commute with the bottom-row augmentations. -/
  augmentation_naturality :
    I.augmentation ≫ ((flipFunctor A (up ℤ) (up ℤ)).map hom).f 0 =
      base.hom ≫ J.augmentation

attribute [reassoc] Map.augmentation_naturality

namespace Map

variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}
variable {N : CartanEilenbergResolution M}

end Map

end CochainComplex.CartanEilenbergResolution
