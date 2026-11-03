/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Ph.InverseImage
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Comparison of ph and étale sheaves

The canonical comparison units are invertible on sheaves from the small étale
site. Positive higher direct images vanish for locally torsion abelian sheaves.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open AlgebraicGeometry.AlgebraicSpace.PhComparison
open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PhComparison

end AlgebraicGeometry.AlgebraicSpace.PhComparison

end

end
