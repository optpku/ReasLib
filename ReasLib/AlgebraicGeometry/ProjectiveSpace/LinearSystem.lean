/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Coordinate
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.VectorSpace
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.DegreeOpenSections
public import ReasLib.Algebra.DirectSum.InternalGrading
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NonvanishingOpen
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Basis.SectionFamilies

/-!
# Morphisms defined by linear systems

A generating linear map from a vector space into the global sections of an invertible module
defines an explicit quotient, lift, and morphism to the projective scheme of the vector space.
The construction is compatible with subspaces and with homogeneous coordinates after choosing
a basis.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.VectorSpace.LinearSystem

variable {k : Type u} [Field k]
variable {V : Type u} [AddCommGroup V] [Module k V]

/-- The sheaf morphism adjoint to a bundled linear map into global sections. -/
noncomputable def evaluation
    (X : Over (Spec (CommRingCat.of k))) (L : X.left.Modules)
    (ψ : ModuleCat.of k V ⟶ Scheme.Hom.globalSectionsMod X.hom L) :
    (Scheme.Modules.pullback X.hom).obj (moduleSheaf k V) ⟶ L :=
  Scheme.Modules.pullbackTildeHom X.hom (ModuleCat.of k V) L ψ

/-- A linear system generates an invertible module when its adjoint evaluation morphism is
epimorphic. -/
def Generates
    (X : Over (Spec (CommRingCat.of k))) (L : X.left.Modules)
    (ψ : ModuleCat.of k V ⟶ Scheme.Hom.globalSectionsMod X.hom L) : Prop :=
  Epi (evaluation X L ψ)

/-- Generation by a linear system is precisely epimorphicity of its adjoint evaluation map. -/
theorem generates_iff
    (X : Over (Spec (CommRingCat.of k))) (L : X.left.Modules)
    (ψ : ModuleCat.of k V ⟶ Scheme.Hom.globalSectionsMod X.hom L) :
    Generates X L ψ ↔ Epi (evaluation X L ψ) :=
  Iff.rfl

namespace SuppliedModel

end SuppliedModel

/-- An actual local trivialization of the invertible module. We use all such charts rather
than choosing one from an admitted existence theorem. -/
structure TrivializingChart
    (X : Over (Spec (CommRingCat.of k))) (L : X.left.Modules) where
  /-- The source open. -/
  U : X.left.Opens
  /-- The open is affine, so its section ring sees the generating epimorphism. -/
  isAffine : IsAffineOpen U
  /-- A specified trivialization on that affine open. -/
  trivialization : (Scheme.Modules.pullback U.ι).obj L ≅
    SheafOfModules.unit U.toScheme.ringCatSheaf

/-- Coefficients of the restricted sections in a specified local trivialization. -/
noncomputable def chartCoefficient
    (X : Over (Spec (CommRingCat.of k))) (L : X.left.Modules)
    (ψ : ModuleCat.of k V ⟶ Scheme.Hom.globalSectionsMod X.hom L)
    (c : TrivializingChart X L) (v : V) : Γ(c.U.toScheme, ⊤) :=
  ((c.trivialization.hom.val.app (Opposite.op ⊤)).hom)
    ((Scheme.Modules.globalSectionsPullback c.U.ι L).hom (ψ v))

/-- Explicit section coordinates on an open where one of the given sections is a generator.
These are input coordinates for a local formula, not a chosen inverse of a sheaf morphism. -/
structure SectionFrame
    (X : Over (Spec (CommRingCat.of k))) (L : X.left.Modules)
    (ψ : ModuleCat.of k V ⟶ Scheme.Hom.globalSectionsMod X.hom L)
    (U : X.left.Opens) where
  /-- Coordinates of all module sections in a specified frame. -/
  coefficient : L.val.obj (Opposite.op U) ≃ₗ[X.left.ringCatSheaf.obj.obj (Opposite.op U)]
    X.left.ringCatSheaf.obj.obj (Opposite.op U)
  /-- A vector whose section is invertible in this frame. -/
  vector : V
  /-- An actual unit giving the coefficient, including its inverse as data. -/
  coefficientUnit : (X.left.ringCatSheaf.obj.obj (Opposite.op U))ˣ
  /-- The supplied unit is exactly the chosen section's coefficient. -/
  coefficientUnit_eq : (coefficientUnit : X.left.ringCatSheaf.obj.obj (Opposite.op U)) =
    coefficient ((L.val.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom (ψ vector))

/-- Source opens carrying explicit section-frame coordinates. -/
def sectionFrameBasis
    (X : Over (Spec (CommRingCat.of k))) (L : X.left.Modules)
    (ψ : ModuleCat.of k V ⟶ Scheme.Hom.globalSectionsMod X.hom L) : Set X.left.Opens :=
  {U | Nonempty (SectionFrame X L ψ U)}

/-- The family of sections obtained by evaluating a linear map on a chosen basis. -/
def basisSections
    (n : ℕ) (b : Module.Basis (Fin (n + 1)) k V)
    (X : Over (Spec (CommRingCat.of k))) (L : X.left.Modules)
    (ψ : ModuleCat.of k V ⟶ Scheme.Hom.globalSectionsMod X.hom L) :
    Fin (n + 1) → Scheme.Hom.globalSectionsMod X.hom L :=
  fun i ↦ ψ (b i)

/-- A basis section is the image of the corresponding basis vector. -/
theorem basisSections_apply
    (n : ℕ) (b : Module.Basis (Fin (n + 1)) k V)
    (X : Over (Spec (CommRingCat.of k))) (L : X.left.Modules)
    (ψ : ModuleCat.of k V ⟶ Scheme.Hom.globalSectionsMod X.hom L)
    (i : Fin (n + 1)) :
    basisSections n b X L ψ i = ψ (b i) :=
  rfl

end AlgebraicGeometry.ProjectiveSpace.VectorSpace.LinearSystem
