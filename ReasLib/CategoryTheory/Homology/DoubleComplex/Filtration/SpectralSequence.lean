/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.DoubleComplex.Filtration
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence

/-!
# Spectral Sequences of a Double Complex

This leaf supplies the joint existence interface for the spectral sequences associated to the
two standard filtrations of a cohomological double complex.  Page computations, boundedness, and
convergence remain in their finer-grained owner modules.

@stack 0130
-/

@[expose] public section

open CategoryTheory ComplexShape

universe v u

namespace HomologicalComplex₂

namespace Filtration

namespace SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]

end SpectralSequence

end Filtration

end HomologicalComplex₂
