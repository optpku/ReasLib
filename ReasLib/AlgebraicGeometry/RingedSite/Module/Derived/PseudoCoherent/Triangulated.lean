/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.PseudoCoherent
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Triangles of pseudo-coherent derived module sheaves

For a fixed degree, pseudo-coherence has the shifted two-out-of-three property expected from
strict-perfect approximations.  The object property and its shift API are named here so downstream
developments do not have to rebuild local approximation or rotation arguments.
-/

open CategoryTheory CategoryTheory.Pretriangulated

noncomputable section

universe u v w

set_option checkBinderAnnotations false

namespace RingedSite.Hom.ModuleDerived

variable  [UnivLE.{max u v, w}]



namespace IsMPseudoCoherent

end IsMPseudoCoherent

end RingedSite.Hom.ModuleDerived
