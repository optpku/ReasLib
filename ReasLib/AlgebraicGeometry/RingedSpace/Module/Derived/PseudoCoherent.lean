/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Pseudo-coherent derived modules on ringed spaces

Pseudo-coherence on a ringed space is the specialization of the ringed-site predicates to its
canonical site of opens.  This file is the stable facade used by ringed-space developments;
open-cover characterizations live in `PseudoCoherent.Local`.
-/

open AlgebraicGeometry
open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

namespace CochainComplex

end CochainComplex

namespace ModuleDerived

end ModuleDerived

namespace CochainComplex

end CochainComplex

end AlgebraicGeometry.RingedSpace

namespace SheafOfModules

variable {X : AlgebraicGeometry.RingedSpace.{u}}

end SheafOfModules
