/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommLocalHomComplex
public import Mathlib.Algebra.Homology.Single

/-!
# Complexes used in local Hom augmentations

This module re-exports the noncommutative local Hom complex setup, including
the index identity for shifting the source coordinate, and the single-term
complex construction. Single-term complexes give the degree-zero target of
a source augmentation and the degree-zero source of a target augmentation.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace LocalHomResolutionAugmentation
variable {A R : Type (u + 1)} [CommRing A] [Ring R]
variable (h : A →+* R) (hc : ∀ (a : A) (r : R), h a * r = r * h a)
variable (Y : Scheme.{u})
variable [Y.smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable {F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R)}
variable {K : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)}
variable (L : ChainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R)) ℕ)
variable (J : CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)) ℕ)
variable (α : L ⟶ (ChainComplex.single₀ _).obj F)
variable (β : (CochainComplex.single₀ _).obj K ⟶ J)

end LocalHomResolutionAugmentation
