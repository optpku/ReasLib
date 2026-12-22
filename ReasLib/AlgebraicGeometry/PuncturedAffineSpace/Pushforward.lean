/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.Algebra.Module.Graded.Shift
public import ReasLib.Algebra.Module.Graded.NatToInt
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated
public import ReasLib.AlgebraicGeometry.PuncturedAffineSpace.Projectivization

/-!
# Pushforward of modules along projectivization

Associated sheaves from the polynomial spectrum restrict to punctured affine space along the
coordinate-spectrum comparison, and their projectivization pushforwards decompose into twists.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedAffineSpace

variable (A : Type u) [CommRing A] (n : ℕ)

/-- The comparison of punctured affine `(n + 1)`-space with `Spec(A[T_0,...,T_n])`. -/
noncomputable def toCoordinateSpectrum :
    (puncturedOpen (projectiveIndex n) A).toScheme ⟶
      Spec (CommRingCat.of (coordinateRing (Fin (n + 1)) A)) :=
  (puncturedOpen (projectiveIndex n) A).ι ≫
    (coordinateModelIso (projectiveIndex n) A).hom ≫
      Spec.map (CommRingCat.ofHom
        ((MvPolynomial.renameEquiv A
            (Equiv.ulift : projectiveIndex n ≃ Fin (n + 1))).symm.toRingEquiv.toRingHom))

/-- The restriction of the affine associated sheaf of a module to punctured affine space. -/
noncomputable def tildeRestrict
    (M : Type u) [AddCommGroup M] [Module (coordinateRing (Fin (n + 1)) A) M] :
    (puncturedOpen (projectiveIndex n) A).toScheme.Modules :=
  (Scheme.Modules.pullback (toCoordinateSpectrum A n)).obj
    (tilde (ModuleCat.of (CommRingCat.of (coordinateRing (Fin (n + 1)) A)) M))

end AlgebraicGeometry.PuncturedAffineSpace
