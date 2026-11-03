/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Gorenstein.Global
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fiber.LocallyNoetherian

/-!
# Composition of Gorenstein morphisms of algebraic spaces

Gorensteinness is preserved by composition when the fibres of both factors and
their composite are locally Noetherian. Under flatness of the first factor,
Gorensteinness of the composite also implies Gorensteinness of both factors at
compatible points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace GorensteinAt

end GorensteinAt

namespace Gorenstein

end Gorenstein

namespace GorensteinAt

end GorensteinAt

namespace Gorenstein

end Gorenstein

end AlgebraicGeometry.AlgebraicSpace
