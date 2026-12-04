/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.RingTheory.DividedPowers.Differential

/-!
# Divided-power de Rham theory

This module collects the differential theory imports for divided-power polynomials
and the algebraic machinery for organizing differential forms into complexes.
It re-exports Kähler de Rham theory, tensor products, the monoidal category of
modules, and the theory of homological complexes and their short complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory ComplexShape ModuleCat MonoidalCategory TensorProduct

universe u

namespace DPPolynomial.DeRham

variable (A : Type u) [CommRing A] (ι : Type u)

end DPPolynomial.DeRham
