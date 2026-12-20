/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.AlgebraicGeometry.Scheme.EtaleEquivalenceRelation

/-!
# Coordinate-axes étale equivalence relation

This module records the union of coordinate axes `U = Spec(k[x, y] / (xy))` in `𝔸²_k`
and the étale equivalence relation `R = Δ(U) ⨿ Δ'(U \ {0_U})` whose second summand is
the graph of the axis-flipping automorphism `σ : (x, y) ↦ (y, x)` on `D(x + y)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme
open MvPolynomial
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CoordinateAxesQuotient

/-- The base scheme `Spec k`. -/
abbrev base (k : Type u) [Field k] : Scheme.{u} := Spec (CommRingCat.of.{u} k)

/-- The relation polynomial `xy` in `k[x, y]`. -/
def relationPoly (k : Type u) [Field k] : MvPolynomial (ULift.{u} (Fin 2)) k :=
  X (ULift.up (0 : Fin 2)) * X (ULift.up (1 : Fin 2))

/-- The principal ideal `(xy)` in `k[x, y]`. -/
def relationIdeal (k : Type u) [Field k] : Ideal (MvPolynomial (ULift.{u} (Fin 2)) k) :=
  Ideal.span {relationPoly k}

/-- The coordinate ring `k[x, y] / (xy)` of the union of the coordinate axes. -/
def coordinateRing (k : Type u) [Field k] : Type u :=
  MvPolynomial (ULift.{u} (Fin 2)) k ⧸ relationIdeal k

/-- The coordinate ring is a commutative ring. -/
instance instCommRing_coordinateRing (k : Type u) [Field k] : CommRing (coordinateRing k) :=
  inferInstanceAs (CommRing (MvPolynomial (ULift.{u} (Fin 2)) k ⧸ relationIdeal k))

/-- The coordinate ring is a `k`-algebra. -/
instance instAlgebra_coordinateRing (k : Type u) [Field k] : Algebra k (coordinateRing k) :=
  inferInstanceAs (Algebra k (MvPolynomial (ULift.{u} (Fin 2)) k ⧸ relationIdeal k))

/-- The union of the coordinate axes `U = Spec(k[x, y] / (xy))` as a scheme over `Spec k`. -/
def cover (k : Type u) [Field k] : Over (base k) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (coordinateRing k))))

/-- The underlying scheme of the cover is the spectrum of the coordinate ring. -/
theorem cover_left (k : Type u) [Field k] :
    (cover k).left = Spec (CommRingCat.of (coordinateRing k)) := rfl

/-- The structure morphism of the cover is `Spec` of the algebra map `k → k[x, y] / (xy)`. -/
theorem cover_hom (k : Type u) [Field k] :
    (cover k).hom = Spec.map (CommRingCat.ofHom (algebraMap k (coordinateRing k))) := rfl

/-- The closed immersion of the coordinate axes into `𝔸²_k`. -/
def toAffinePlane (k : Type u) [Field k] : (cover k).left ⟶ 𝔸(ULift.{u} (Fin 2); base k) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (relationIdeal k))) ≫
    (AffineSpace.SpecIso (ULift.{u} (Fin 2)) (CommRingCat.of.{u} k)).inv

/-- The class of the `i`-th coordinate in the global sections of `U`. -/
def coord (k : Type u) [Field k] (i : ULift.{u} (Fin 2)) : Γ((cover k).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (coordinateRing k))).inv
    (Ideal.Quotient.mk (relationIdeal k) (X i))

/-- The global section `x + y` on `U`. -/
def sumSection (k : Type u) [Field k] : Γ((cover k).left, ⊤) :=
  coord k (ULift.up (0 : Fin 2)) + coord k (ULift.up (1 : Fin 2))

/-- The automorphism of `k[x, y]` swapping the two variables. -/
def flipRename (k : Type u) [Field k] :
    MvPolynomial (ULift.{u} (Fin 2)) k ≃ₐ[k] MvPolynomial (ULift.{u} (Fin 2)) k :=
  MvPolynomial.renameEquiv k
    (Equiv.swap (ULift.up (0 : Fin 2)) (ULift.up (1 : Fin 2)))

/-- Evaluation of polynomials at the origin `(0, 0)`. -/
def originEvalPoly (k : Type u) [Field k] : MvPolynomial (ULift.{u} (Fin 2)) k →+* k :=
  MvPolynomial.eval₂Hom (RingHom.id k) (fun _ ↦ 0)

/-- The basic open `D(x + y) ⊆ U`, which is `U \ {0_U}`. -/
def puncturedOpen (k : Type u) [Field k] : (cover k).left.Opens :=
  (cover k).left.basicOpen (sumSection k)

/-- The open `U \ {0_U}` as a scheme over `Spec k`. -/
def puncturedOver (k : Type u) [Field k] : Over (base k) :=
  Over.mk ((puncturedOpen k).ι ≫ (cover k).hom)

/-- The structure morphism of `puncturedOver` is the composite of the open immersion with the
structure map of `U`. -/
theorem puncturedOver_hom (k : Type u) [Field k] :
    (puncturedOver k).hom = (puncturedOpen k).ι ≫ (cover k).hom := rfl

/-- The open immersion `U \ {0_U} ⟶ U` as a morphism over `Spec k`. -/
def puncturedι (k : Type u) [Field k] : puncturedOver k ⟶ cover k :=
  Over.homMk (puncturedOpen k).ι

/-- The underlying scheme map of `puncturedι` is the open immersion of `D(x + y)`. -/
theorem puncturedι_left (k : Type u) [Field k] :
    (puncturedι k).left = (puncturedOpen k).ι := rfl

/-- The inclusion of `U \ {0_U}` into `U` is an open immersion. -/
instance instIsOpenImmersion_puncturedι (k : Type u) [Field k] :
    IsOpenImmersion (puncturedι k).left := inferInstanceAs (IsOpenImmersion (puncturedOpen k).ι)

/-- The relative diagonal `Δ ⟶ U ×_k U`. -/
def diagonalHom (k : Type u) [Field k] : cover k ⟶ cover k ⨯ cover k :=
  prod.lift (𝟙 (cover k)) (𝟙 (cover k))

/-- The `i`-th summand of the relation scheme: `U` on the diagonal index, and `U \ {0_U}`
on the graph index. -/
def relationComponent (k : Type u) [Field k] : Bool → Over (base k)
  | false => cover k
  | true => puncturedOver k

/-- The diagonal summand of the relation is the cover `U`. -/
theorem relationComponent_false (k : Type u) [Field k] :
    relationComponent k false = cover k := rfl

/-- The graph summand of the relation is the punctured cover `U \ {0_U}`. -/
theorem relationComponent_true (k : Type u) [Field k] :
    relationComponent k true = puncturedOver k := rfl

/-- The relation scheme `R = Δ ⨿ Δ'` as an object over `Spec k`. -/
def relationOver (k : Type u) [Field k] : Over (base k) :=
  ∐ relationComponent k

end AlgebraicGeometry.AlgebraicSpace.CoordinateAxesQuotient
