/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.StrictHenselization
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.PuncturedSpectrum
public import ReasLib.CategoryTheory.GaloisFunctorDiagram

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory

universe u w

namespace AlgebraicGeometry.PuncturedSpectrum

variable {A : Type u} [CommRing A] [IsLocalRing A]
variable (Ash : Type u) [CommRing Ash] [Algebra A Ash] [IsStrictHenselizationOf A Ash]

end AlgebraicGeometry.PuncturedSpectrum
