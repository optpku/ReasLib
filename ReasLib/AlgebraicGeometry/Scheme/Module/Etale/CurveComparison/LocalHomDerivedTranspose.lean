/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.LocalHomCurveTranspose
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Cochain
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow
public import ReasLib.Algebra.Homology.Embedding.Functor

/-!
# The source augmentation in cochain degrees

For the local Hom transpose, `LocalHomDerivedTranspose.sourceMap` places a
chain complex of étale module sheaves in nonpositive cochain degrees. It
extends the given augmentation along the degree embedding and then uses the
canonical identification of the extended target with the sheaf in cochain
degree zero.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace LocalHomDerivedTranspose
variable {A R : Type (u + 1)} [CommRing A] [Ring R]
variable (h : A →+* R) (hc : ∀ (a : A) (r : R), h a * r = r * h a)
variable (Y : Scheme.{u})
variable [Y.smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable [Y.smallEtaleTopology.HasSheafCompose
  (NoncommLocalHom.modules (NoncommLocalHom.opScalarHom h hc))]
variable [Y.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars (RingEquiv.opOp R).toRingHom)]
variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable (L : ChainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R)) ℕ)
variable (B : ChainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ)) ℕ)
variable (J : CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)) ℕ)

variable {F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R)}
variable (α : L ⟶ (ChainComplex.single₀ _).obj F) [QuasiIso α]

/-- Extend the specified source augmentation to negative cochain degrees,
then use the canonical single-complex extension identification. -/
def sourceMap : L.extend ComplexShape.embeddingDownNat ⟶
    (CochainComplex.singleFunctor (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R)) 0).obj F :=
  HomologicalComplex.extendMap α ComplexShape.embeddingDownNat ≫
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat F 0 0 rfl).hom

variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))]

end LocalHomDerivedTranspose
