/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Ordered
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.IdealComplement

/-!
# Ordered Čech terms for ideal complements

This module brings together the ordered Čech construction for a finite family in a
commutative ring and local cohomology supported on the zero locus of an ideal. The
Čech terms are products of module localizations indexed by increasing tuples. For
generators of an ideal, these tuples index intersections in the principal-open cover
of the complement of its zero locus.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open LocalizedModule.Away.Cech

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules
namespace IdealComplement

variable {A : Type u} [CommRing A]

end IdealComplement
end AlgebraicGeometry.Scheme.Modules
