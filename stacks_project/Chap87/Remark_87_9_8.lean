/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalScheme.ChosenFppf.Affine
import StacksCheckRecall

/-!
# Remark 87.9.8

Over a terminal base, the functor of points of an EGA affine formal scheme
`Spf(A)` is the fppf-sheaf colimit of `h_Spec(A ⧸ I)` as `I` runs over ideals
of definition. Hence it is a classical affine formal algebraic space, and the
category of affine EGA formal schemes is equivalent to the category of
classical affine formal algebraic spaces.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.ChosenBigFppfSite

namespace AlgebraicGeometry.FormalScheme

/- Remark 87.9.8. The canonical affine functor of points is an equivalence. -/

end AlgebraicGeometry.FormalScheme
