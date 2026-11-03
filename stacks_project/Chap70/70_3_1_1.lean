/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Presheaf.Fiber.Pullback
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite Limits AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Over

/- 70.3.1.1: For a transformation `a : F ⟶ G` of functors `(Over S)ᵒᵖ ⥤ Type`, a
scheme `T` over `S`, and a section `y : G.obj (op T)`, the fibre functor
`fiberFunctor a y` is the pullback of `Functor.whiskerLeft (Over.map T.hom).op a` against
the constant singleton (pre)sheaf, with the morphism from the singleton (pre)sheaf
given by `terminalSection y`. -/

end AlgebraicGeometry.Scheme.Over
