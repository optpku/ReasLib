/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.FppfSpectralSequence

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Functor
open scoped Simplicial

universe u

/- Lemma 85.33.6: An fppf hypercovering of an algebraic space gives a canonical
spectral sequence from the étale cohomology of its stages to that of its
augmentation target. -/

