/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cardinally bounded derived base-change approximations

@stack 0GYI

This leaf owns the concrete comparison and homology maps used by the cardinal approximation
lemma for a map of complexes.  The chapter-facing theorem is a thin specialization of the
source-independent `Approximation` proposition below.
-/

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe v u

namespace CategoryTheory

namespace CochainComplex

variable {R : Type u} [Ring R]

/-- The cardinal of all terms of a cochain complex, with the degree remembered. -/
@[stacks 0GYI "total cardinal of a cochain complex"]
def totalCardinal (K : CochainComplex (ModuleCat.{v, u} R) ℤ) : Cardinal.{max u v + 1} :=
  Cardinal.lift.{max u v + 1, max u v}
    (Cardinal.mk (ULift.{max u v} (Σ i : ℤ, (K.X i : Type v))))

end CochainComplex

namespace ModuleCat.DerivedExtension

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Stacks 0GYI: cochain complexes of modules over a ring. -/
@[stacks 0GYI "cochain complexes of modules"]
abbrev Cpx (R : Type u) [Ring R] := CochainComplex (ModuleCat.{u, u} R) ℤ

/-- The cochain-level restriction-of-scalars functor for a ring homomorphism. -/
@[stacks 0GYI "cochain restriction of scalars"]
abbrev restrictionComplex (σ : R →+* S) : Cpx S ⥤ Cpx R :=
  (ModuleCat.restrictScalars.{u} σ).mapHomologicalComplex (up ℤ)

/-- The map of restricted complexes induced by a compatible pair of subobjects. -/
@[stacks 0GYI "restriction to compatible subcomplexes"]
noncomputable def restrict {M : Cpx R} {N : Cpx S}
    (σ : R →+* S) (M₁ : Subobject M) (N₁ : Subobject N)
    (a : M ⟶ (restrictionComplex σ).obj N)
    (h : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors
      (M₁.arrow ≫ a)) :
    (M₁ : Cpx R) ⟶ (restrictionComplex σ).obj (N₁ : Cpx S) :=
  (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).factorThru
      (M₁.arrow ≫ a) h ≫
    (Subobject.underlyingIso ((restrictionComplex σ).map N₁.arrow)).hom

/-- The homology map induced by enlarging the target subcomplex. -/
@[stacks 0GYI "homology map of a target enlargement"]
noncomputable def targetMap {N : Cpx S}
    (N₁ N₂ : Subobject N) (hN : N₁ ≤ N₂) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).obj
        (DerivedCategory.Q.obj (N₁ : Cpx S)) ⟶
      (DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).obj
        (DerivedCategory.Q.obj (N₂ : Cpx S)) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u, u} S) i).map
    (DerivedCategory.Q.map (Subobject.ofLE N₁ N₂ hN))

/-- The cardinal of the disjoint union of all source and target terms.  This is the formal
counterpart of the source expression `|⋃ Mⁱ ∪ ⋃ Nⁱ|`; the degree index is retained in each sigma. -/
@[stacks 0GYI "pair cardinal of two complexes"]
def pairCardinal {M : Cpx R} {N : Cpx S} : Cardinal :=
  M.totalCardinal + N.totalCardinal

/-- A compatible enlargement of a pair of source and target subcomplexes.  The subobjects are
concrete fields; only the containment and compatibility laws are propositions. -/
@[stacks 0GYI "compatible subcomplex enlargement"]
structure Enlargement {M : Cpx R} {N : Cpx S} (σ : R →+* S)
    (a : M ⟶ (restrictionComplex σ).obj N) (M₁ : Subobject M) (N₁ : Subobject N)
    (h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a)) where
  /-- The enlarged source subcomplex. -/
  source : Subobject M
  /-- The enlarged target subcomplex. -/
  target : Subobject N
  /-- The source enlargement contains the initial source subcomplex. -/
  source_le : M₁ ≤ source
  /-- The target enlargement contains the initial target subcomplex. -/
  target_le : N₁ ≤ target
  /-- The original map restricts to the enlarged pair. -/
  compatible :
    (Subobject.mk ((restrictionComplex σ).map target.arrow)).Factors (source.arrow ≫ a)

/-- The cardinal bound for an enlargement. -/
@[stacks 0GYI "cardinal bound for a subcomplex enlargement"]
def CardinalBound {M : Cpx R} {N : Cpx S} {σ : R →+* S}
    {a : M ⟶ (restrictionComplex σ).obj N} {M₁ : Subobject M} {N₁ : Subobject N}
    {h₁ : (Subobject.mk ((restrictionComplex σ).map N₁.arrow)).Factors (M₁.arrow ≫ a)}
    (κ : Cardinal) (E : Enlargement σ a M₁ N₁ h₁) : Prop :=
  pairCardinal (M := (E.source : Cpx R)) (N := (E.target : Cpx S)) ≤
    max κ (pairCardinal (M := (M₁ : Cpx R)) (N := (N₁ : Cpx S)))

/-- The canonical cardinal attached to a commutative-ring map. -/
@[stacks 0GYI "cardinal attached to a ring map"]
def mapCardinal (_ : R →+* S) : Cardinal.{u + 1} :=
  max (Cardinal.lift.{u + 1, u} (Cardinal.mk R))
    (max (Cardinal.lift.{u + 1, u} (Cardinal.mk S))
      (Cardinal.lift.{u + 1, u} Cardinal.aleph0))

end ModuleCat.DerivedExtension

end CategoryTheory
