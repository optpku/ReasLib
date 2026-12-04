/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.Different.Support
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ZeroScheme
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.RegularSection

/-!
# The different and zero schemes of sections of invertible sheaves

This module collects the support theory for the different and the theory of zero schemes
of sections of invertible module sheaves. These zero schemes are locally principal, and
the regularity condition on a section is that its map from the structure sheaf be injective.
The divisor interface relates this condition to being an effective Cartier divisor.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory SheafOfModules
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom
namespace RelativeDualizingSheaf

end RelativeDualizingSheaf
end Hom
end Scheme
end AlgebraicGeometry
