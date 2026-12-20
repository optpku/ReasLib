/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing.Presentation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite

/-!
# Affine sections for relative dualizing sheaves

This file sets up affine-section constructions for the study of relative dualizing sheaves.
For nested affine opens, restriction of sections is semilinear over the restriction map of
the structure sheaf. Restricting scalars on the smaller section module lets us view the same
map as linear over the larger section ring. This applies in particular to sections on a
principal open of an affine open.

An isomorphism of module sheaves induces an isomorphism of modules on each affine open.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : Y ⟶ X)
variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
variable [LocallyOfFiniteType f] [LocallyQuasiFinite f]

/-- The semilinear restriction map on module sections between nested affine opens. -/
noncomputable def restrictSections (M : Y.Modules) (V V' : Y.affineOpens)
    (hV : V' ≤ V) :
    Γ(M, V) →ₛₗ[
      (Y.presheaf.map
        (homOfLE (X := Y.Opens) hV).op).hom] Γ(M, V') :=
  M.val.restrictₛₗ (homOfLE (X := Y.Opens) hV).op

/-- The linear-map view of restriction after restricting scalars to the larger affine
section ring. -/
def restrictSectionsLinear (M : Y.Modules) (V V' : Y.affineOpens)
    (hV : V' ≤ V) :
    Γ(M, V) →ₗ[Γ(Y, V)]
      (ModuleCat.restrictScalars
        (Y.presheaf.map
          (homOfLE (X := Y.Opens) hV).op).hom).obj
        ((RingedSpace.moduleSectionsEvaluationFunctor
          Y.toRingedSpace V').obj M) :=
  (M.val.map (homOfLE (X := Y.Opens) hV).op).hom

/-- The section module on an affine principal open, regarded as a module over the ring of
sections on the ambient affine open. -/
abbrev principalSections (M : Y.Modules) (V : Y.affineOpens) (b : Γ(Y, V)) :
    ModuleCat Γ(Y, V) :=
  (ModuleCat.restrictScalars
    (Y.presheaf.map
      (homOfLE (X := Y.Opens) (Y.affineBasicOpen_le b)).op).hom).obj
    ((RingedSpace.moduleSectionsEvaluationFunctor Y.toRingedSpace
      (Y.affineBasicOpen b)).obj M)

/-- A module over the smaller affine section ring, restricted to the larger affine section
ring along the actual scheme restriction map. -/
abbrev restrictedAffineModule (V V' : Y.affineOpens) (hV : V' ≤ V)
    (M : ModuleCat Γ(Y, V')) : ModuleCat Γ(Y, V) :=
  (ModuleCat.restrictScalars
    (Y.presheaf.map (homOfLE (X := Y.Opens) hV).op).hom).obj M

namespace RelativeDualizingSheaf

/-- A module-sheaf isomorphism induces an isomorphism on sections of an affine open. -/
def sectionsIso {M N : Y.Modules} (i : M ≅ N) (V : Y.affineOpens) :
    (RingedSpace.moduleSectionsEvaluationFunctor Y.toRingedSpace V).obj M ≅
      (RingedSpace.moduleSectionsEvaluationFunctor Y.toRingedSpace V).obj N :=
  (RingedSpace.moduleSectionsEvaluationFunctor Y.toRingedSpace V).mapIso i

end RelativeDualizingSheaf

end AlgebraicGeometry.Scheme.Hom
