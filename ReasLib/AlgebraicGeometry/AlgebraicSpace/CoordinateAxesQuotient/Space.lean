/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AffineSpace.OverRing
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Polynomial.Basic
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.Representability
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.UniversalHomeomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CoordinateAxesQuotient.Relation

/-!
# The coordinate-axes quotient algebraic space

This module records the fppf sheaf quotient `X = U / R` of the coordinate axes by the
étale relation given by the diagonal and punctured axis-swap graph, together with the descended
morphism `X ⟶ 𝔸¹_k` induced by `(x, y) ↦ x + y`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.AlgebraicSpace.Sheaf (isUniversalHomeomorphism)
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CoordinateAxesQuotient

/-- The affine line `𝔸¹_k` as a scheme over `Spec k`. -/
def affineLine (k : Type u) [Field k] : Over (Spec (.of k)) :=
  Over.mk (((Scheme.affineSpaceOfRing 1 k) ↘ (Spec (.of k))))

/-- The underlying scheme of `affineLine` is affine 1-space over `k`. -/
theorem affineLine_left (k : Type u) [Field k] :
    (affineLine k).left = (Scheme.affineSpaceOfRing 1 k) := rfl

/-- The structure morphism of `affineLine` is the canonical map `𝔸¹_k ⟶ Spec k`. -/
theorem affineLine_hom (k : Type u) [Field k] :
    (affineLine k).hom = ((Scheme.affineSpaceOfRing 1 k) ↘ (Spec (.of k))) := rfl

/-- The unique coordinate function on `𝔸¹_k`. -/
def affineLineCoord (k : Type u) [Field k] : Γ((affineLine k).left, ⊤) :=
  AffineSpace.coord (Spec (.of k)) (ULift.up (0 : Fin 1))

/-- The basic open `D(t) ⊆ 𝔸¹_k`. -/
def puncturedAffineLineOpen (k : Type u) [Field k] : (affineLine k).left.Opens :=
  (affineLine k).left.basicOpen (affineLineCoord k)

/-- The open `𝔸¹_k \ {0}` as a scheme over `Spec k`. -/
def puncturedAffineLineOver (k : Type u) [Field k] : Over (Spec (.of k)) :=
  Over.mk ((puncturedAffineLineOpen k).ι ≫ (affineLine k).hom)

/-- The structure morphism of `puncturedAffineLineOver` is the open immersion followed by
the structure map of the affine line. -/
theorem puncturedAffineLineOver_hom (k : Type u) [Field k] :
    (puncturedAffineLineOver k).hom =
      (puncturedAffineLineOpen k).ι ≫ (affineLine k).hom := rfl

/-- The open immersion `𝔸¹_k \ {0} ⟶ 𝔸¹_k` as a morphism over `Spec k`. -/
def puncturedAffineLineι (k : Type u) [Field k] : puncturedAffineLineOver k ⟶ affineLine k :=
  Over.homMk (puncturedAffineLineOpen k).ι

/-- The underlying scheme map of `puncturedAffineLineι` is the open immersion of `D(t)`. -/
theorem puncturedAffineLineι_left (k : Type u) [Field k] :
    (puncturedAffineLineι k).left = (puncturedAffineLineOpen k).ι := rfl

/-- The inclusion of `𝔸¹_k \ {0}` into the affine line is an open immersion. -/
instance instIsOpenImmersion_puncturedAffineLineι (k : Type u) [Field k] :
    IsOpenImmersion (puncturedAffineLineι k).left := inferInstanceAs (IsOpenImmersion (puncturedAffineLineOpen k).ι)

/-- The origin of `𝔸¹_k`, viewed as a scheme over `Spec k`. -/
def affineLineOriginOver (k : Type u) [Field k] : Over (Spec (.of k)) :=
  Over.mk (AffineSpace.homOfVector (𝟙 (Spec (.of k))) (fun _ : ULift.{u} (Fin 1) ↦ 0) ≫ (affineLine k).hom)

/-- The origin morphism `Spec k ⟶ 𝔸¹_k` over `Spec k`. -/
def affineLineOriginToAffineLine (k : Type u) [Field k] :
    affineLineOriginOver k ⟶ affineLine k :=
  Over.homMk (AffineSpace.homOfVector (𝟙 (Spec (.of k))) (fun _ : ULift.{u} (Fin 1) ↦ 0))

/-- The underlying scheme morphism of `affineLineOriginToAffineLine` is the zero section. -/
theorem affineLineOriginToAffineLine_left (k : Type u) [Field k] :
    (affineLineOriginToAffineLine k).left =
      AffineSpace.homOfVector (𝟙 (Spec (.of k))) (fun _ : ULift.{u} (Fin 1) ↦ 0) := rfl

/-- The morphism `U ⟶ 𝔸¹_k` given by `(x, y) ↦ x + y` commutes with the structure
morphisms to `Spec k`. -/
private theorem sumOver_w (k : Type u) [Field k] :
    AffineSpace.homOfVector (cover k).hom (fun _ : ULift.{u} (Fin 1) ↦ sumSection k) ≫
        (affineLine k).hom = (cover k).hom :=
  AffineSpace.homOfVector_over _ _

/-- The morphism `U ⟶ 𝔸¹_k` sending `(x, y)` to `x + y`. -/
def sumOver (k : Type u) [Field k] : cover k ⟶ affineLine k :=
  Over.homMk
    (AffineSpace.homOfVector (cover k).hom (fun _ : ULift.{u} (Fin 1) ↦ sumSection k))
    (by exact sumOver_w k)

/-- The underlying scheme morphism of `sumOver` is `homOfVector` of the section `x + y`. -/
theorem sumOver_left (k : Type u) [Field k] :
    (sumOver k).left =
      AffineSpace.homOfVector (cover k).hom (fun _ : ULift.{u} (Fin 1) ↦ sumSection k) := rfl

/-- The affine line over `k` is an integral scheme. -/
instance instIsIntegral_affineLine (k : Type u) [Field k] :
    AlgebraicGeometry.IsIntegral (affineLine k).left := inferInstanceAs (AlgebraicGeometry.IsIntegral (Scheme.affineSpaceOfRing 1 k))

/-- The affine line over `k` is a locally Noetherian scheme. -/
instance instIsLocallyNoetherian_affineLine (k : Type u) [Field k] :
    AlgebraicGeometry.IsLocallyNoetherian (affineLine k).left := by
  change AlgebraicGeometry.IsLocallyNoetherian (Scheme.affineSpaceOfRing 1 k)
  let e := AffineSpace.SpecIso (ULift.{u} (Fin 1)) (CommRingCat.of k)
  let : IsIso e.hom := Iso.isIso_hom e
  let : IsOpenImmersion e.hom := IsOpenImmersion.of_isIso e.hom
  exact isLocallyNoetherian_of_isOpenImmersion e.hom

/-- The affine line over `k` is a Noetherian scheme. -/
instance instIsNoetherian_affineLine (k : Type u) [Field k] :
    AlgebraicGeometry.IsNoetherian (affineLine k).left where
  toCompactSpace := inferInstanceAs (CompactSpace (Scheme.affineSpaceOfRing 1 k))

/-- The top open of the affine line is nonempty. -/
instance instNonempty_top_affineLine (k : Type u) [Field k] :
    Nonempty (⊤ : (affineLine k).left.Opens) :=
  ⟨⟨genericPoint (affineLine k).left, Set.mem_univ _⟩⟩

end AlgebraicGeometry.AlgebraicSpace.CoordinateAxesQuotient
