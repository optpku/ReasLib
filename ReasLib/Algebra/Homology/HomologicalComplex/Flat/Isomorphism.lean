/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphism transport for termwise-flat homological complexes

Termwise flatness depends only on the isomorphism class of a homological complex.  This file
owns the shape-general transport API; category-specific files should expose only genuinely useful
specializations.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace HomologicalComplex.IsTermwiseFlat

variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C] [MonoidalCategory C]
variable {I : Type w} {c : ComplexShape I}

end HomologicalComplex.IsTermwiseFlat
