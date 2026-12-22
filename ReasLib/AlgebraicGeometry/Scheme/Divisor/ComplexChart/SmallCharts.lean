/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import Mathlib.AlgebraicGeometry.Cover.Open
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Rees.Blowup
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart

/-!
# A small, fixed coordinate family over the original perfect input

Arbitrary module carriers make the type of all DivisorComplexCharts large.
Here every term is the specified finite coordinate module `Fin (rank n) → R`.
Consequently the entire index lives in the universe of the base scheme, which
is necessary to glue without enlarging the universe of the output scheme.
No coordinate chart is selected from the remaining cover theorem.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.PerfectGraphAtlas

/-- Small coordinate data: actual finite ranks and linear differentials. -/
structure CoordinateComplex (R : Type u) [CommRing R] where
  rank : ℤ → ℕ
  differential : ∀ i j : ℤ, (Fin (rank i) → R) →ₗ[R] (Fin (rank j) → R)
  shape : ∀ i j, ¬ (ComplexShape.up ℤ).Rel i j → differential i j = 0
  squareZero : ∀ i j k, (differential j k).comp (differential i j) = 0

namespace CoordinateComplex

/-- The complex is constructed on these coordinate modules, not selected by existence. -/
def toComplex {R : Type u} [CommRing R] (A : CoordinateComplex R) :
    CochainComplex (ModuleCat R) ℤ where
  X i := ModuleCat.of R (Fin (A.rank i) → R)
  d i j := ModuleCat.ofHom (A.differential i j)
  shape i j h := by rw [A.shape i j h]; rfl
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    exact A.squareZero i j k

/-- Every term has the actual finite standard basis. -/
theorem finiteFree {R : Type u} [CommRing R] (A : CoordinateComplex R) :
    A.toComplex.IsTermwiseFiniteFree := by
  constructor
  intro i
  change Module.Free R (Fin (A.rank i) → R) ∧ Module.Finite R (Fin (A.rank i) → R)
  exact ⟨inferInstance, inferInstance⟩

theorem differential_apply {R : Type u} [CommRing R] (A : CoordinateComplex R)
    (i j : ℤ) (x : Fin (A.rank i) → R) :
    A.toComplex.d i j x = A.differential i j x := rfl

end CoordinateComplex

variable {X Y : Scheme.{u}} (E : RingedSpace.ModuleDerived X.toRingedSpace)
   (p : Y ⟶ X) (D : Y.IdealSheafData)

end AlgebraicGeometry.Scheme.PerfectGraphAtlas
