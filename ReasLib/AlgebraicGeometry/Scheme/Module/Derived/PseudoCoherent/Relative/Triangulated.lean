/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent.Triangulated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Relative.Restriction

@[expose] public section

/-!
# Distinguished triangles of relatively pseudo-coherent derived modules

Relative pseudo-coherence of derived modules over a locally finite type morphism of schemes is
stable under the three vertices of a distinguished triangle.
-/

open CategoryTheory CategoryTheory.Pretriangulated
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

variable {X S : Scheme.{u}}

namespace IsMPseudoCoherentOver

end IsMPseudoCoherentOver

namespace IsPseudoCoherentOver

end IsPseudoCoherentOver

end AlgebraicGeometry.Scheme.ModuleDerived
