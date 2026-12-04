/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Equivalence

/-!
# Quasi-coherent modules and affine schemes

This module re-exports the full subcategory `Scheme.QCoh X` of module sheaves
on a scheme `X`, together with the theory of affine schemes and equivalences
of categories. These are the ingredients for comparing quasi-coherent sheaves
on an affine scheme with modules over its ring of global functions.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.QCoh

end AlgebraicGeometry.Scheme.QCoh
