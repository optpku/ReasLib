/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricAlgebra.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Symmetric
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Basic
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Underlying

/-!
# The universal map from a symmetric algebra

This file constructs the morphism from the symmetric algebra of a quasi-coherent module sheaf
to a quasi-coherent algebra induced by a map into its underlying module.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.SymmetricAlgebra

variable {S : Scheme.{u}} (ℱ : S.Modules) [ℱ.IsQuasicoherent]
variable (A : S.QcAlgebraUnder)

/-- The objectwise symmetric-algebra map induced by a module-sheaf morphism into the
underlying module of a quasi-coherent algebra. -/
noncomputable def liftApp
    (f : ℱ ⟶ QcAlgebraUnder.underlyingModule S A)
    (U : (Opens S)ᵒᵖ) :
    PresheafOfModules.SymmetricAlgebra.commRingObj S.presheaf ℱ.val U ⟶
      A.obj.right.obj.obj U :=
  -- Local instance justification (defeq pin): SymmetricAlgebra.lift must use the algebra structure induced by the sectionwise structure map A.obj.hom.hom.app U.
  letI : Algebra (S.presheaf.obj U) (A.obj.right.obj.obj U) :=
    (A.obj.hom.hom.app U).hom.toAlgebra
  CommRingCat.ofHom
    (_root_.SymmetricAlgebra.lift
      (PresheafOfModules.SymmetricAlgebra.homApp S.presheaf f.val U).hom).toRingHom

end AlgebraicGeometry.Scheme.SymmetricAlgebra
