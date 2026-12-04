/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Hom.Boundary
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Determinant
public import ReasLib.Algebra.Module.End.FiniteLength

/-!
# Determinants and morphisms of two-periodic complexes

This module reexports the signed determinant of an exact two-periodic
endomorphism complex and the determinant, trace, and characteristic polynomial
of endomorphisms of finite-length modules over a local ring. It also reexports
finite-length results for kernels and cokernels of morphisms of two-periodic
complexes and the identification of homology with the terms of a complex whose
differentials vanish.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism.Hom

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {K L : TwoPeriodicEndomorphism (ModuleCat.{v} R)}

end CategoryTheory.TwoPeriodicEndomorphism.Hom
