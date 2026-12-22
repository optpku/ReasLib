/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.FormalSpectrum.PowerStages
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Ideal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeTheoreticImage.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Completion

/-!
# Affine Spf morphisms from algebra maps

An `A`-algebra structure on a ring `B` induces a morphism of fppf sheafy
formal spectra
`completionAlongSubspace (V(IB) ↪ Spec(B)) ⟶
completionAlongSubspace (Spec(A ⧸ I) ↪ Spec(A))`, by postcomposition with
`Spec.map (algebraMap A B)`. The power-stage maps
`Spec(B ⧸ (IB) ^ (n + 1)) ⟶ Spec(A ⧸ I ^ (n + 1))` remain as a comparison
bridge, not as the `Spf` morphism itself.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TypeCat
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

/-- The affine scheme `Spec(A)` as an algebraic space over `S`. -/
def specOver {A : Type u} [CommRing A] {S : Scheme.{u}}
    (hA : Spec (.of A) ⟶ S) : AlgebraicSpace S :=
  ofOver (Over.mk hA)

/-- The closed immersion `Spec(A ⧸ I) ⟶ Spec(A)` of algebraic spaces over `S`. -/
def closedImmersion {A : Type u} [CommRing A] {S : Scheme.{u}}
    (hA : Spec (.of A) ⟶ S) (I : Ideal A) :
    specOver (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ hA) ⟶
      specOver hA :=
  ofOverHomMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) rfl

/-- The morphism `Spec(B) ⟶ Spec(A)` of algebraic spaces over `S` induced by
`algebraMap A B`. -/
def algebraMapOver {A : Type u} (B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] {S : Scheme.{u}} (hA : Spec (.of A) ⟶ S) :
    specOver (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ hA) ⟶ specOver hA :=
  ofOverHomMk (Spec.map (CommRingCat.ofHom (algebraMap A B))) rfl

end AlgebraicGeometry.AffineFormalAlgebraicSpace
