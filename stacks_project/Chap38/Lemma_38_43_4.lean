/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap38.Lemma_38_43_3
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ideal.Eta.Derived.LocallyFree
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace.IdealSheaf.Eta.Derived

universe u

/- Lemma 38.43.4: a good triple with a locally bounded finite locally free representative
has such a representative for its derived ideal-sheaf eta. -/

