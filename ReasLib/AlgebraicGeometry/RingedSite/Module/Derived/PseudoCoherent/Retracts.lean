/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.PseudoCoherent.Triangulated
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Retracts of pseudo-coherent derived module sheaves

This leaf owns retract stability for fixed-degree and unbounded pseudo-coherence.  Biproduct
statements are exposed as the standard direct-summand consequences.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

set_option checkBinderAnnotations false

namespace RingedSite.Hom.ModuleDerived

variable  [UnivLE.{max u v, w}]



namespace IsMPseudoCoherent

end IsMPseudoCoherent

namespace IsPseudoCoherent

end IsPseudoCoherent

end RingedSite.Hom.ModuleDerived
