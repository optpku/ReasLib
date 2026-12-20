/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Hom
public import ReasLib.Algebra.Homology.ComplexShape
public import ReasLib.Algebra.Homology.HomologicalComplex.Acyclic.Homology
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.Tactic.FinCases

/-!
# Homology and finite length for two-periodic complexes

A two-periodic cochain complex with zero differentials has homology canonically
isomorphic to its term in each degree. For a morphism of two-periodic
endomorphisms of modules over a commutative local ring, the underlying map has
finite-length kernel if its source has finite length and finite-length cokernel
if its target has finite length.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism.Hom

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K L : TwoPeriodicEndomorphism C}

/-- If every differential of a cochain complex vanishes, its homology in each degree is
canonically isomorphic to its term in that degree. -/
noncomputable def zeroDifferentialHomologyIso
    (A : CochainComplex C (ZMod 2)) (hA : ∀ i j, A.d i j = 0) (i : ZMod 2) :
    A.homology i ≅ A.X i :=
  A.isoHomologyι i ((ComplexShape.up (ZMod 2)).next i) rfl
      (hA i ((ComplexShape.up (ZMod 2)).next i)) ≪≫
    (A.pOpcyclesIso ((ComplexShape.up (ZMod 2)).prev i) i rfl
      (hA ((ComplexShape.up (ZMod 2)).prev i) i)).symm

end CategoryTheory.TwoPeriodicEndomorphism.Hom

namespace CategoryTheory.TwoPeriodicEndomorphism.Hom

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {K L : TwoPeriodicEndomorphism (ModuleCat.{v} R)}

/-- The kernel of a map out of a finite-length module has finite length. -/
theorem kernel_isFiniteLength (f : Hom K L) (hK : IsFiniteLength R K.X) :
    IsFiniteLength R (kernel f.hom : ModuleCat R) := by
  exact hK.of_injective (f := (kernel.ι f.hom).hom)
    ((ModuleCat.mono_iff_injective (kernel.ι f.hom)).mp inferInstance)

/-- The cokernel of a map into a finite-length module has finite length. -/
theorem cokernel_isFiniteLength (f : Hom K L) (hL : IsFiniteLength R L.X) :
    IsFiniteLength R (cokernel f.hom : ModuleCat R) := by
  exact hL.of_surjective (f := (cokernel.π f.hom).hom)
    ((ModuleCat.epi_iff_surjective (cokernel.π f.hom)).mp inferInstance)

end CategoryTheory.TwoPeriodicEndomorphism.Hom
