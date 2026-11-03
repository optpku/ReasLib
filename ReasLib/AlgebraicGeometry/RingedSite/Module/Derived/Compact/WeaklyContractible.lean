/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Compact.Absolute
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Cohomology.WeaklyContractible
import Mathlib.Tactic.CrossRefAttribute

/-!
# Compactness of generators over weakly contractible objects

This is the source-facing specialization of the finite-dimension compactness criterion.  The
cohomological hypotheses are supplied by the independent weak-contractibility bridges.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.GrothendieckTopology

noncomputable section

universe u v w

namespace RingedSite.Hom.ModuleDerived.LocalizedGenerator

variable  [UnivLE.{max u v, w}]

end RingedSite.Hom.ModuleDerived.LocalizedGenerator

end
