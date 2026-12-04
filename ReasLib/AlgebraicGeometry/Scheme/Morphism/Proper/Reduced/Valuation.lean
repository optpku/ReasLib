/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.Algebra.Module.ContentIdeal.ValuationRing
public import ReasLib.RingTheory.Valuation.Localization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Proper and flat morphisms over valuation rings

This module brings together scheme fibers, flat and proper morphisms, and
the algebra of valuation rings. Its algebra imports cover content ideals
of modules over valuation rings and the valuation-ring structures associated
with localization at a prime and quotient by a prime.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
