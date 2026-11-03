/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.CohenMacaulayDim1
import StacksCheckRecall

/-!
# Cohen–Macaulay curves of relative dimension 1

There is an open substack `𝒞urves^{CM, 1} ⊂ 𝒞urves` classifying Cohen–Macaulay
families of curves of relative dimension 1, equivalently proper Cohen–Macaulay
schemes that are equidimensional of dimension 1 over a field.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace Spaces
namespace Curves

/- Lemma 109.8.2: the Cohen–Macaulay families of curves of relative dimension
one form an open substack, represented universally by opens of family bases. -/

end Curves
end Spaces
end AlgebraicGeometry.AlgebraicSpace
