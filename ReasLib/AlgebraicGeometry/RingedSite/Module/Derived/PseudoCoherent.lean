/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.StrictlyPerfect

@[expose] public section

/-!
# Pseudo-coherent module complexes on ringed sites

This module owns the representative-based pseudo-coherence predicates for complexes and derived
objects of module sheaves on a bundled ringed site.  The local strict-perfect approximation
criterion is separated into `PseudoCoherent.Local`.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe u v w

set_option checkBinderAnnotations false

section

variable [UnivLE.{max u v, w}]

namespace CochainComplex

end CochainComplex

-- Local instance justification (defeq pin): DerivedCategory.Q must use the standard module-sheaf localization fixed by RingedSite.Hom.ModuleDerived.

namespace RingedSite.Hom.ModuleDerived

open _root_.CochainComplex

end RingedSite.Hom.ModuleDerived

namespace CochainComplex

end CochainComplex

namespace RingedSite.DerivedCategory

open _root_.CochainComplex
open _root_.RingedSite.Hom.ModuleDerived

section

end

end RingedSite.DerivedCategory

end
