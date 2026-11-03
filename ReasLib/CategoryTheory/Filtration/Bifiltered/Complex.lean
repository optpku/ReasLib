/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Additive
public import ReasLib.CategoryTheory.Filtration.Bifiltered.ZeroMorphisms
public import ReasLib.CategoryTheory.Filtration.Complex.Functors

@[expose] public section

/-!
# Bifiltered cochain complexes

A bifiltered cochain complex is a cochain complex in bifiltered objects. The two functors to
filtered complexes retain one filtration at a time and share the same underlying cochain complex.
-/

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe v u

namespace CategoryTheory

variable (A : Type u) [Category.{v} A] [HasZeroMorphisms A]

namespace BifilteredComplex

variable {A}

end BifilteredComplex

end CategoryTheory
