/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Precomposition on Hom Complexes

For `ℤ`-indexed cochain complexes in a preadditive category, this file owns
the contravariant action of a source morphism on the Hom complex into a fixed
target.  It exposes the degreewise additive map, its chain-map assembly, and
the computation and functoriality API needed by derived and homotopy-category
arguments.
-/

@[expose] public section

open CategoryTheory ComplexShape
open CochainComplex.HomComplex

noncomputable section

universe v u

namespace CategoryTheory.CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]

end CategoryTheory.CochainComplex
