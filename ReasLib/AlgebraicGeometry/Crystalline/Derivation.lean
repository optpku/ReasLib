/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Module
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials

/-!
# Derivation imports for crystalline module sheaves

This module brings together crystalline module sheaves and the pullback
comparison for relative differentials on ringed spaces. Crystalline module
data assign a module sheaf to each thickening and a comparison map to each
morphism of thickenings. The differential comparison is characterized by the
action of its adjoint on the universal relative derivation.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry RelativeDerivation

universe u

namespace CrystallineModuleSheaf

end CrystallineModuleSheaf

end
