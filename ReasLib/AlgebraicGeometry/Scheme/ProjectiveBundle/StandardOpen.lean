/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.QuotientChart
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.DegreeOne
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.CategoryTheory.Monoidal.InvertibleQuotient.IsoClass
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Lift
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.DegreeOneQuotient

/-!
# Standard-open coordinates for symmetric projective bundles

A standard-open factorization records an arbitrary affine refinement of a
test scheme, an affine open in the base-changed projective bundle, and
symmetric-algebra coordinates identifying the restricted section with the
augmentation.  The associated conormal morphism is constructed from the
induced map on augmentation ideals.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProjectiveBundle.SymmetricPresentation

variable {X P : Scheme.{u}} {ℰ : X.Modules} [ℰ.IsQuasicoherent]
variable {π : P ⟶ X}

/-- The basic open determined by an element in an explicit affine relative-Proj model. -/
def relativeProjBasicOpen (D : Scheme.Hom.AbsoluteProjModel)
    (a : D.ring) : D.proj.Opens :=
  @AlgebraicGeometry.Proj.basicOpen D.grade D.ring D.ring.commRing
    D.gradeSetLike D.gradeAddSubgroupClass D.grading D.grading_inst a

/-- The degree-zero homogeneous-localization ring of an explicit affine relative-Proj model. -/
noncomputable def relativeProjAwayRing (D : Scheme.Hom.AbsoluteProjModel)
    (a : D.ring) : CommRingCat.{u} := by
  -- Local instance justification (defeq pin): expose the stored homogeneous carriers.
  letI : SetLike D.grade D.ring := D.gradeSetLike
  -- Local instance justification (defeq pin): expose the stored additive subgroup structures.
  letI : AddSubgroupClass D.grade D.ring := D.gradeAddSubgroupClass
  -- Local instance justification (defeq pin): expose the stored graded-ring structure.
  letI : GradedRing D.grading := D.grading_inst
  exact CommRingCat.of (HomogeneousLocalization.Away D.grading a)

/-- The canonical spectrum coordinate of a positive-degree basic open in an explicit affine
relative-Proj model. -/
noncomputable def relativeProjBasicOpenIsoSpec (D : Scheme.Hom.AbsoluteProjModel)
    (a : D.ring)
    (ha : a ∈ @SetLike.coe D.grade D.ring D.gradeSetLike (D.grading 1)) :
    (relativeProjBasicOpen D a).toScheme ≅ Spec (relativeProjAwayRing D a) := by
  -- Local instance justification (defeq pin): expose the stored homogeneous carriers.
  letI : SetLike D.grade D.ring := D.gradeSetLike
  -- Local instance justification (defeq pin): expose the stored additive subgroup structures.
  letI : AddSubgroupClass D.grade D.ring := D.gradeAddSubgroupClass
  -- Local instance justification (defeq pin): expose the stored graded-ring structure.
  letI : GradedRing D.grading := D.grading_inst
  exact AlgebraicGeometry.Proj.basicOpenIsoSpec D.grading a ha (by omega)

/-- The ring of ambient functions pulled back to an open in the source of a projective-bundle
section. -/
abbrev ambientSectionRing {T : Scheme.{u}} {f : T ⟶ X} (σ : Lift π f) (U : T.Opens) :=
  ((TopCat.Sheaf.pullback CommRingCat.{u} σ.baseChangeSection.toShHom.hom.base).obj
    (pullback π f).sheaf).obj.obj (op U)

/-- The inverse-image structure-sheaf map of a projective-bundle section. -/
abbrev sectionStructureMap {T : Scheme.{u}} {f : T ⟶ X} (σ : Lift π f) :=
  RingedSpace.Hom.inverseImageStructureSheafHomComm σ.baseChangeSection.toShHom

namespace StandardOpenFactorization

variable  {T : Scheme.{u}} {f : T ⟶ X}
variable {σ : Lift π f} {U : T.Opens}
variable {C : AlgebraicGeometry.Proj.SymmetricQuotientChart
  (T.presheaf.obj (op U)) (((Scheme.Modules.pullback f).obj ℰ).val.obj (op U))}

end StandardOpenFactorization

end AlgebraicGeometry.Scheme.ProjectiveBundle.SymmetricPresentation
