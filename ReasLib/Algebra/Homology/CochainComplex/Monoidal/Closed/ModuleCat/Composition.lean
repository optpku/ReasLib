/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Monoidal
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed.ModuleCat.Source

/-!
# Coordinates of composition on module-valued Hom complexes

The complex map `InternalHom.Module.comp` is the canonical owner.  This leaf exposes its
homogeneous coordinates without unfolding the closed-monoidal construction.  A raw coordinate
composes two selected homogeneous maps; the full component additionally transports the target to
the chosen total degree.

@stack 0A8I
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.HomComplex

namespace CategoryTheory.CochainComplex.InternalHom.Module.Composition

variable {R : Type u} [CommRing R]

end CategoryTheory.CochainComplex.InternalHom.Module.Composition
