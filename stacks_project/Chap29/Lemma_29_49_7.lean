/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FunctionField.Stalk
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry TopologicalSpace

universe u

/- Lemma 29.49.7 (1): noncontainment of irreducible closed subsets of an integral separated
scheme is reflected by noncontainment of their generic-point stalk images in the function field. -/

/- Lemma 29.49.7 (2): if a closed point lies outside an irreducible closed subset, then some
function regular near that point has germ outside the subset's generic-point stalk image. -/

