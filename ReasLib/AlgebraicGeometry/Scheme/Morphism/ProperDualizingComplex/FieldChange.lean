/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback

/-!
# Field extension and proper dualizing complexes

This module collects the inputs for changing the ground field of a proper scheme.
It reexports the stability of properness under base change, the dimension index
used in proper duality, and the derived pullback API for complexes with
quasicoherent cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace DerivedQCoh
namespace ProperDualizingComplex

end ProperDualizingComplex
end DerivedQCoh
end Scheme
end AlgebraicGeometry
