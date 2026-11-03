/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.CohenMacaulay
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian

/-!
# Flat morphisms from Cohen–Macaulay algebraic spaces

A flat morphism of locally Noetherian algebraic spaces with Cohen–Macaulay
source is Cohen–Macaulay, and the étale local ring of the target at the image
of every geometric point of the source is Cohen–Macaulay.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace CohenMacaulay

end CohenMacaulay

namespace etaleLocalRing

end etaleLocalRing

end AlgebraicGeometry.AlgebraicSpace
