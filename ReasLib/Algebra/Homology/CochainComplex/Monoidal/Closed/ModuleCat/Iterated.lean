/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Monoidal
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed.ModuleCat
public import ReasLib.CategoryTheory.Monoidal.Closed.Source
public import ReasLib.RingTheory.Finiteness.Projective

/-!
# Coordinates of the iterated Hom-complex comparison

The canonical map
`Hom^•(L, M) ⊗ K ⟶ Hom^•(Hom^•(K, L), M)` is owned by
`CategoryTheory.CochainComplex.InternalHom.Module.iterated`.  This leaf records the reusable
coordinate API needed for degreewise calculations.  It distinguishes the raw coordinate, whose
inner source is one homogeneous map module, from the full component obtained by precomposing with
the projection out of `Hom^•(K, L)`.

@stack 0A60
@stack 0A61
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.HomComplex

namespace CategoryTheory.CochainComplex.InternalHom.Module.Iterated

variable {R : Type u} [CommRing R]

/-- The target family of the fixed-`r` raw coordinate block in total degree `n`. -/
@[stacks 0A60 "target family of an iterated Hom coordinate block"]
abbrev blockFamily (K L M : CochainComplex (ModuleCat R) ℤ) (n r p : ℤ) :
    ModuleCat R :=
  (ihom (degreeFamily R K L p r)).obj (M.X ((r + p) + (n - r)))

end CategoryTheory.CochainComplex.InternalHom.Module.Iterated
