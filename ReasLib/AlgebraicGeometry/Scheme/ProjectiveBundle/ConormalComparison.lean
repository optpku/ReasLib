/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.QuotientChart
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Localization.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.CategoryTheory.Monoidal.InvertibleQuotient.IsoClass
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.StandardOpen
public import ReasLib.CategoryTheory.Limits.Shapes.Pullback.Graph

/-!
# Canonical conormal comparisons for projective bundles

These maps transport an explicit representative of an invertible quotient
class to the pullback of the tautological quotient and then apply the conormal
morphism constructed from symmetric homogeneous coordinates.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProjectiveBundle.SymmetricPresentation.ConormalAtlas

variable {X P : Scheme.{u}} {ℰ : X.Modules} [ℰ.IsQuasicoherent]
variable {π : P ⟶ X}  

/-- The canonical morphism from a projective bundle to its base change along the identity of
the base. -/
noncomputable def sectionAmbientMap : P ⟶ pullback π (𝟙 X) :=
  pullback.lift (𝟙 P) π (by simp)

/-- A section and its identity-base-change section form the canonical ambient square. -/
def sectionConormalSquare (σ : Lift π (𝟙 X)) :
    CommSq (𝟙 X) σ.hom σ.baseChangeSection (sectionAmbientMap (π := π)) :=
  ⟨by
    apply pullback.hom_ext
    · simp only [Lift.baseChangeSection, sectionAmbientMap, pullback.lift_fst,
        Category.assoc, Category.comp_id, Category.id_comp]
    · simpa only [Lift.baseChangeSection, sectionAmbientMap, pullback.lift_snd,
        Category.assoc, Category.comp_id] using σ.fac.symm⟩

/-- The ambient comparison from the base change along `g ≫ f` to the base change along `f`. -/
noncomputable def precompAmbientMap {T R : Scheme.{u}} {f : T ⟶ X}
    (σ : Lift π f) (g : R ⟶ T) :
    pullback π (g ≫ f) ⟶ pullback π f :=
  pullback.lift (pullback.fst π (g ≫ f))
    (pullback.snd π (g ≫ f) ≫ g)
    (by simpa [Category.assoc] using pullback.condition (f := π) (g := g ≫ f))

end AlgebraicGeometry.Scheme.ProjectiveBundle.SymmetricPresentation.ConormalAtlas
