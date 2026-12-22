/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.Single
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import ReasLib.Algebra.Module.PrincipalParts.BaseChange
public import ReasLib.Algebra.Module.PrincipalParts.RingHom
public import ReasLib.Algebra.Module.PrincipalParts.RingHom.FirstOrder
public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction

/-!
# First principal parts of a module on the polynomial site

For an `A`-algebra `B` and a `B`-module `M`, this module constructs the simplicial `P_•`-module
`P¹_{P_n/A}(restrictScalars (augmentationHom n) M)`, the first principal-parts sequence of
those `P_n`-modules, the underived degreewise extension-of-scalars functor along
`P_n → B` (to be left-derived), and the evaluation complexes of the flat
cotangent tensor and of the constant module `M`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Functor.LaxMonoidal
open Opposite
open AlgebraicTopology
open HomologicalComplex
open ComplexShape
open scoped Simplicial

noncomputable section

universe u

namespace Algebra.CotangentComplex.Atiyah

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The object of `Under (CommRingCat.of A)` associated to an `A`-algebra `B`. -/
abbrev under : Under (CommRingCat.of A) :=
  Under.mk (CommRingCat.ofHom (algebraMap A B))

/-- Restriction of `M` along `P → Q → B` compared with restriction along `P → B`. -/
def restrictModuleComp {P Q : Type u} [CommRing P] [CommRing Q]
    (b : P →+* Q) (τ : P →+* B) (τ' : Q →+* B)
    (hτ : τ = τ'.comp b) (M : ModuleCat.{u} B) :
    (ModuleCat.restrictScalars τ).obj M ⟶
      (ModuleCat.restrictScalars b).obj ((ModuleCat.restrictScalars τ').obj M) :=
  (ModuleCat.restrictScalarsComp' b τ' τ hτ).hom.app M

/-- The constant simplicial commutative ring on `B`. -/
def constantSimplicialCommRing : SimplexCategoryᵒᵖ ⥤ CommRingCat.{u} :=
  (Functor.const _).obj (under A B).right

/-- The comparison from a `P`-tensor of restrictions to the restriction of a `Q`-tensor. -/
def restrictCotangentTensor {P Q : Type u} [CommRing P] [CommRing Q]
    (b : P →+* Q) (f : CommRingCat.of A ⟶ CommRingCat.of Q) (N : ModuleCat.{u} Q) :
    (ModuleCat.restrictScalars b).obj (CommRingCat.KaehlerDifferential f) ⊗
        (ModuleCat.restrictScalars b).obj N ⟶
      (ModuleCat.restrictScalars b).obj (CommRingCat.KaehlerDifferential f ⊗ N) :=
  μ (ModuleCat.restrictScalars b) (CommRingCat.KaehlerDifferential f) N

/-- The constant simplicial `B`-module with value `M`. -/
def simplicialConstant (M : ModuleCat.{u} B) :
    SimplicialObject (ModuleCat.{u} (under A B).right) :=
  (Functor.const _).obj M

/-- The cochain complex of `B`-modules obtained from the constant simplicial module `M`. -/
def constantComplex (M : ModuleCat.{u} B) : CochainComplex (ModuleCat.{u} B) ℤ :=
  ((alternatingFaceMapComplex (ModuleCat.{u} B)).obj
      (simplicialConstant A B M)).extend ComplexShape.embeddingDownNat

/-- The cohomological degree `-n` term of `constantComplex` is `M`. -/
def constantComplex_X (M : ModuleCat.{u} B) (n : ℕ) :
    (constantComplex A B M).X (-n) ≅ M :=
  extendXIso
    ((alternatingFaceMapComplex (ModuleCat.{u} B)).obj (simplicialConstant A B M))
    ComplexShape.embeddingDownNat (rfl : ComplexShape.embeddingDownNat.f n = -n)

/-- The degree-zero component of `constantToSingle` is the identification of the
simplicial value with `M`. -/
def constantComplex_X₀ (M : ModuleCat.{u} B) :
    (constantComplex A B M).X 0 ≅ M :=
  constantComplex_X A B M 0

end Algebra.CotangentComplex.Atiyah

end
