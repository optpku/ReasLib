/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.KFlat
public import ReasLib.Algebra.Homology.HomologicalComplex.KFlat.Relative.Isomorphism
import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphism transport for K-flat homological complexes

This file supplies the standard isomorphism-invariance API for shape-general monoidal
K-flatness.
@stack 06XZ
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace HomologicalComplex.IsKFlat

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C]
variable {I : Type w} [AddMonoid I] [DecidableEq I]
  {c : ComplexShape I} [c.TensorSigns]

end HomologicalComplex.IsKFlat
