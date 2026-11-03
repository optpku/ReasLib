/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Godement.Step
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Zero
public import ReasLib.AlgebraicTopology.CosimplicialObject.Augmented.AlternatingCoface
public import ReasLib.CategoryTheory.Endofunctor.MonadResolution.Evaluation

/-!
# The functorial Godement resolution

The Godement monad produces an augmented cosimplicial module sheaf whose degree `n` is the
`(n + 1)`-fold Godement step.  Passing to the alternating-coface complex gives the canonical
functorial Godement complex and its augmentation from degree zero.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology
open scoped AlgebraicGeometry CategoryTheory.IteratedEndofunctor Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Godement

end AlgebraicGeometry.RingedSpace.Godement
