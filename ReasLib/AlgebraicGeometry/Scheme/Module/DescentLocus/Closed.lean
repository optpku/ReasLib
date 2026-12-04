/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.DescentLocus
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.Proper
import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.ValuationRing
import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Valuation

/-!
# Tools for closed descent loci of scheme modules

This module re-exports closed immersions, geometric integrality, invertible modules,
and the predicate for representing a module descent locus. The predicate characterizes
factorization through the representing morphism by whether the base-changed module
comes from a finite locally free module on the new base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules.RepresentsDescentLocus

end AlgebraicGeometry.Scheme.Modules.RepresentsDescentLocus
