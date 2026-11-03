/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.QuotientChart
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.CanonicalAlgebra
public import ReasLib.AlgebraicGeometry.Scheme.Module.Associated.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.CategoryTheory.Monoidal.InvertibleQuotient

/-! Actual affine Proj(Sym Γ(E)) and its generator-to-O(1) quotient map. -/
@[expose] public section
open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.AffineProjSym
variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]

abbrev grading := Proj.SymmetricQuotientChart.grading R M

/-- Constants land in the degree-zero piece of Sym M. -/
def baseToZero : R →+* grading R M 0 where
  toFun r := ⟨algebraMap R (SymmetricAlgebra R M) r, by
    simpa only [grading, Proj.SymmetricQuotientChart.grading, pow_zero] using
      (Submodule.mem_one.mpr ⟨r, rfl⟩)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

variable {Y : Scheme.{u}} [IsAffine Y] (E : Y.Modules) [E.IsQuasicoherent]

/-- The ring and module are the genuine affine global sections of E. -/
abbrev baseRing : CommRingCat.{u} := Y.presheaf.obj (op ⊤)
abbrev sections : ModuleCat (baseRing (Y := Y)) := Y.toRingedSpace.moduleGlobalSectionsFunctor.obj E

end AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.AffineProjSym
