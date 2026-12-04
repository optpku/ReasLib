/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.IdealPower.Predicate
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.IdealComplement

/-!
# Ideal-power torsion and ideal complements

This module re-exports predicates for modules annihilated by a fixed power of an
ideal and for modules whose elements are individually annihilated by powers of
that ideal. It also re-exports the local cohomology modules supported on the zero
locus of the ideal.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.IdealComplement

end AlgebraicGeometry.Scheme.Modules.IdealComplement
