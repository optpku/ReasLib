/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import ReasLib.AlgebraicGeometry.AffineSpace.AdditiveGroup
public import ReasLib.AlgebraicGeometry.Scheme.EtaleEquivalenceRelation
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.Variety.AffinePresentation

/-!
# The affine-line involution algebraic space

The affine line `U = 𝔸¹_k` over `Spec k` has a relation `j : Δ ⨿ Γ ⟶ U ×_k U` whose
first summand is the relative diagonal and whose second summand is the graph of `x ↦ -x`
on `D(x)`. Its fppf quotient sheaf has the canonical quotient map as an atlas. In
characteristic different from two, the quotient is an algebraic space that is
quasi-separated but not locally separated.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution

/-- The index type of the relation scheme: `false` for the diagonal summand `Δ`, and `true`
for the graph summand `Γ`. -/
abbrev relationIndex : Type := Bool

/-- The relation index is the boolean with `false` for `Δ` and `true` for `Γ`. -/
theorem relationIndex_eq : relationIndex = Bool := rfl

/-- The relation index is `u`-small, so the coproduct of relation summands exists in `Scheme`. -/
instance instSmallRelationIndex : Small.{u} relationIndex := inferInstance

/-- The base scheme `Spec k`. -/
abbrev base (k : Type u) [Field k] : Scheme.{u} := Spec (CommRingCat.of.{u} k)

/-- The base scheme is the spectrum of `k`. -/
theorem base_eq (k : Type u) [Field k] : base k = Spec (CommRingCat.of.{u} k) := rfl

/-- The affine line `U = 𝔸¹_k` as a scheme over `Spec k`. -/
def cover (k : Type u) [Field k] : Over (base k) :=
  Over.mk (affineSpaceOverFieldHom k 1)

/-- The underlying scheme of the cover is affine 1-space over `k`. -/
theorem cover_left (k : Type u) [Field k] :
    (cover k).left = AffineSpaceOverField k 1 := rfl

/-- The structure morphism of the cover is the canonical map `𝔸¹_k ⟶ Spec k`. -/
theorem cover_hom (k : Type u) [Field k] :
    (cover k).hom = affineSpaceOverFieldHom k 1 := rfl

/-- The unique coordinate function on the affine line over `k`. -/
def coord (k : Type u) [Field k] : Γ((cover k).left, ⊤) :=
  AffineSpace.coord (base k) (ULift.up (0 : Fin 1))

/-- `coord k` is the standard coordinate of `𝔸¹_k`. -/
theorem coord_eq (k : Type u) [Field k] :
    coord k = AffineSpace.coord (base k) (ULift.up (0 : Fin 1)) := rfl

/-- The basic open `D(x) ⊆ 𝔸¹_k` on which the coordinate is invertible. -/
def puncturedOpen (k : Type u) [Field k] : (cover k).left.Opens :=
  (cover k).left.basicOpen (coord k)

/-- The punctured open is the basic open of the unique coordinate. -/
theorem puncturedOpen_eq (k : Type u) [Field k] :
    puncturedOpen k = (cover k).left.basicOpen (coord k) := rfl

/-- A point of the affine line lies in `D(x)` exactly when it lies in the basic open of the
coordinate. -/
theorem mem_puncturedOpen_iff (k : Type u) [Field k] (x : (cover k).left) :
    x ∈ puncturedOpen k ↔ x ∈ (cover k).left.basicOpen (coord k) := Iff.rfl

/-- The open `D(x)` as a scheme over `Spec k`. -/
def puncturedOver (k : Type u) [Field k] : Over (base k) :=
  Over.mk ((puncturedOpen k).ι ≫ (cover k).hom)

/-- The structure morphism of `puncturedOver` is the composite of the open immersion with the
structure map of the affine line. -/
theorem puncturedOver_hom (k : Type u) [Field k] :
    (puncturedOver k).hom = (puncturedOpen k).ι ≫ (cover k).hom := rfl

/-- The open immersion `D(x) ⟶ 𝔸¹_k` as a morphism over `Spec k`. -/
def puncturedι (k : Type u) [Field k] : puncturedOver k ⟶ cover k :=
  Over.homMk (puncturedOpen k).ι

/-- The underlying scheme map of `puncturedι` is the open immersion of `D(x)`. -/
theorem puncturedι_left (k : Type u) [Field k] :
    (puncturedι k).left = (puncturedOpen k).ι := rfl

/-- The inclusion of `D(x)` into the affine line is an open immersion. -/
instance instIsOpenImmersion_puncturedι (k : Type u) [Field k] :
    IsOpenImmersion (puncturedι k).left := by
  change IsOpenImmersion (puncturedOpen k).ι
  infer_instance

/-- The relative diagonal `Δ ⟶ U ×_k U` of the affine line. -/
def diagonalHom (k : Type u) [Field k] : cover k ⟶ cover k ⨯ cover k :=
  prod.lift (𝟙 (cover k)) (𝟙 (cover k))

/-- The diagonal summand map is the relative diagonal of `U` over `Spec k`. -/
theorem diagonalHom_eq (k : Type u) [Field k] :
    diagonalHom k = prod.lift (𝟙 (cover k)) (𝟙 (cover k)) := rfl

/-- The `i`-th summand of the relation scheme: the affine line on the diagonal index, and
`D(x)` on the graph index. -/
def relationComponent (k : Type u) [Field k] : relationIndex → Over (base k)
  | false => cover k
  | true => puncturedOver k

/-- The diagonal summand of the relation is the cover `U`. -/
theorem relationComponent_false (k : Type u) [Field k] :
    relationComponent k false = cover k := rfl

/-- The graph summand of the relation is the punctured affine line `D(x)`. -/
theorem relationComponent_true (k : Type u) [Field k] :
    relationComponent k true = puncturedOver k := rfl

/-- The relation scheme `R = Δ ⨿ Γ` as an object over `Spec k`. -/
def relationOver (k : Type u) [Field k] : Over (base k) :=
  ∐ relationComponent k

/-- The underlying object of `relationOver` is the coproduct of the relation summands. -/
theorem relationOver_eq (k : Type u) [Field k] :
    relationOver k = ∐ relationComponent k := rfl

/-- The relation scheme `R = Δ ⨿ Γ` is quasi-compact. -/
instance instCompactSpace_relationOver (k : Type u) [Field k] :
    CompactSpace (relationOver k).left := by
  haveI : IsAffine (cover k).left := by
    change IsAffine 𝔸(ULift.{u} (Fin 1); Spec (CommRingCat.of k))
    infer_instance
  haveI : IsAffine (puncturedOver k).left := by
    change IsAffine ((cover k).left.basicOpen (coord k))
    infer_instance
  haveI : ∀ i : relationIndex, IsAffine (relationComponent k i).left := by
    intro i
    cases i <;> assumption
  haveI : IsAffine (∐ fun i : relationIndex ↦ (relationComponent k i).left) :=
    inferInstance
  haveI : IsAffine (relationOver k).left := by
    refine @IsAffine.of_isIso _ _
      (PreservesCoproduct.iso (Over.forget (base k)) (relationComponent k)).hom
      (Iso.isIso_hom (PreservesCoproduct.iso (Over.forget (base k)) (relationComponent k))) ?_
    change IsAffine (∐ fun i : relationIndex ↦ (relationComponent k i).left)
    infer_instance
  infer_instance

end AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution
