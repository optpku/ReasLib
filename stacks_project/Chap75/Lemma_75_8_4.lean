/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Ext.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GlobalSections.Affine
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open DerivedCategory.TStructure

universe u

/- Lemma 75.8.4: if `A` is Noetherian and `X` is a proper algebraic space over `A`,
then every `A`-module `Ext⁽n⁾(K, L)` is finite when `K` has bounded-above coherent
cohomology and `L` has bounded-below coherent cohomology. -/

