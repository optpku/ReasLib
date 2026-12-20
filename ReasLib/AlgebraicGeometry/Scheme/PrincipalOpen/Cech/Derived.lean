/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.PrincipalOpen.Cech.Alternating
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal

/-!
# Derived comparison for principal-open alternating Cech complexes

For a finite principal-open family on an affine scheme, this module compares the total strict
alternating Cech construction on termwise quasi-coherent complexes with derived sections on the
covered open.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape RingedSpace.Module.Derived.Sections

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PrincipalOpenCech

variable {A : Type u} [CommRing A] {r : ℕ}

/-- Complexes of modules on `Spec(A)` whose terms are quasi-coherent. -/
abbrev QuasiCoherentComplex (A : Type u) [CommRing A] :=
  CochainComplex.TermsIn ℤ
    (RingedSpace.quasiCoherentModuleProperty (Spec (CommRingCat.of A)).toRingedSpace)

/-- Quasi-isomorphisms of termwise quasi-coherent complexes, detected on the underlying
complexes of module sheaves. -/
abbrev quasiCoherentQuasiIso (A : Type u) [CommRing A] :
    MorphismProperty (QuasiCoherentComplex A) :=
  (HomologicalComplex.quasiIso
    (Spec (CommRingCat.of A)).toRingedSpace.Modules (up ℤ)).inverseImage
      CochainComplex.TermsIn.ι

end AlgebraicGeometry.Scheme.PrincipalOpenCech
