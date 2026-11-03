/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ProjectionFormula.ExtRepresentability
public import stacks_project.Chap36.Lemma_36_10_3

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.DerivedCategory DerivedCategory.TStructure
open CategoryTheory.MonoidalClosed
open RingedSpace.Module.Derived RingedSpace.ModuleDerived

noncomputable section

universe u

/- Lemma 36.28.3 (1): through every degree `m`, Ext against the bounded-above
coherent object `E` is naturally approximated by tensoring with a perfect object
on `S`, compatibly with connecting maps. -/

/- Lemma 36.28.3 (2): Ext against the bounded-above coherent object `E` is
naturally represented in every degree by a pseudo-coherent object on `S`,
compatibly with connecting maps. -/

