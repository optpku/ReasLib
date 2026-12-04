/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Descent.MorphismProperty

/-!
# Separated and quasi-finite morphisms in descent

This module re-exports separatedness, local and global quasi-finiteness, and the
scheme precoverages used for descent of morphism properties. The global
quasi-finiteness condition combines finite type with local quasi-finiteness.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom
namespace FiniteType

end FiniteType
end Hom
end Scheme
end AlgebraicGeometry
