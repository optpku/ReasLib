/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme

/-!
# Universal divisors of linear systems

A basis of a finite-dimensional linear system gives an affine parameter space. This file
constructs its universal section and zero scheme, describes the section associated to a
field-valued parameter, and records the resulting fibre identification.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct

noncomputable section

namespace AlgebraicGeometry.LinearSystem

variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k V] {r : ℕ}

/-- A field-valued point of affine parameter space, together with its compatibility with the
fixed field extension. -/
structure AffineParameterPoint (k K : Type) [Field k] [Field K] [Algebra k K]
    (r : ℕ) where
  /-- The underlying morphism from `Spec(K)` to affine parameter space. -/
  toPoint : Spec (CommRingCat.of K) ⟶ 𝔸(Fin r; Spec (CommRingCat.of k))
  /-- The point lies over the morphism `Spec(K) ⟶ Spec(k)` induced by the field extension. -/
  commutes :
    toPoint ≫ (𝔸(Fin r; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)) =
      FieldExtension.specMap k K

/-- The vector corresponding to a field-valued affine parameter point in a chosen basis. -/
noncomputable def pointVector
    {K : Type} [Field K] [Algebra k K]
    (b : Module.Basis (Fin r) k V) (x : AffineParameterPoint k K r) :
    V ⊗[k] K :=
  ∑ i, b i ⊗ₜ[k]
    (Scheme.ΓSpecIso (CommRingCat.of K)).hom
      (x.toPoint.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i))

/-- The affine point vector is the sum of the chosen basis vectors weighted by the point's
coordinates. -/
theorem pointVector_eq_sum
    {K : Type} [Field K] [Algebra k K]
    (b : Module.Basis (Fin r) k V) (x : AffineParameterPoint k K r) :
    pointVector b x =
      ∑ i, b i ⊗ₜ[k]
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom
          (x.toPoint.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i)) :=
  rfl

/-- A field-valued point of an open subset of affine parameter space, compatible with the fixed
field extension. -/
structure AffineParameterOpenPoint
    (k : Type) [Field k]
    (U : (𝔸(Fin r; Spec (CommRingCat.of k))).Opens)
    (K : Type) [Field K] [Algebra k K] where
  /-- The underlying point of the open subscheme. -/
  toPoint : Spec (CommRingCat.of K) ⟶ U
  /-- The induced affine-space point lies over `Spec(K) ⟶ Spec(k)`. -/
  commutes :
    toPoint ≫ U.ι ≫
        (𝔸(Fin r; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)) =
      FieldExtension.specMap k K

/-- The parameter-space product `𝔸^r_k ×_k X`. -/
abbrev parameterSpace (X : Over (Spec (CommRingCat.of k))) : Scheme :=
  Limits.pullback
    (𝔸(Fin r; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)) X.hom

/-- The projection from `𝔸^r_k ×_k X` to `X`. -/
abbrev parameterSpaceProjection (X : Over (Spec (CommRingCat.of k))) :
    (@parameterSpace k _ r X) ⟶ X.left :=
  Limits.pullback.snd
    (𝔸(Fin r; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)) X.hom

/-- The projection from `𝔸^r_k ×_k X` to affine parameter space. -/
abbrev parameterSpaceAffineProjection (X : Over (Spec (CommRingCat.of k))) :
    (@parameterSpace k _ r X) ⟶ 𝔸(Fin r; Spec (CommRingCat.of k)) :=
  Limits.pullback.fst
    (𝔸(Fin r; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)) X.hom

section Universal

variable (X : Over (Spec (CommRingCat.of k)))

/-- The pullback to `𝔸^r_k ×_k X` of the `i`th affine coordinate. -/
noncomputable abbrev parameterCoordinate
    (i : Fin r) : Γ(@parameterSpace k _ r X, ⊤) :=
  (parameterSpaceAffineProjection X).appTop.hom
    (AffineSpace.coord (Spec (CommRingCat.of k)) i)

end Universal

section BaseChange

variable (X : Over (Spec (CommRingCat.of k)))
variable (K : Type) [Field K] [Algebra k K]

/-- The `i`th coefficient of a scalar-extended vector in the chosen tensor-product basis. -/
noncomputable abbrev baseChangeCoefficient
    (b : Module.Basis (Fin r) k V) (v : V ⊗[k] K) (i : Fin r) :
    Γ(FieldExtension.baseChange k K X.hom, ⊤) :=
  (FieldExtension.toBase k K X.hom).appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv
      (((Algebra.TensorProduct.basis K b).repr ((TensorProduct.comm k V K) v)) i))

end BaseChange

/-- A property holds for general scalar-extended vectors when one nonempty Zariski-open subset
of affine parameter space works uniformly over every field extension. -/
def HoldsForGeneralVector
    (b : Module.Basis (Fin r) k V)
    (P : ∀ (K : Type) [Field K] [Algebra k K], V ⊗[k] K → Prop) : Prop :=
  ∃ U : (𝔸(Fin r; Spec (CommRingCat.of k))).Opens,
    Set.Nonempty (U : Set (𝔸(Fin r; Spec (CommRingCat.of k)))) ∧
      ∀ (K : Type) [Field K] [Algebra k K]
        (x : AffineParameterOpenPoint k U K),
        P K (pointVector b
          { toPoint := x.toPoint ≫ U.ι
            commutes := x.commutes })

/-- The general-vector predicate unfolds to a uniform nonempty open condition on all
field-valued points. -/
theorem holdsForGeneralVector_iff
    (b : Module.Basis (Fin r) k V)
    (P : ∀ (K : Type) [Field K] [Algebra k K], V ⊗[k] K → Prop) :
    HoldsForGeneralVector b P ↔
      ∃ U : (𝔸(Fin r; Spec (CommRingCat.of k))).Opens,
        Set.Nonempty (U : Set (𝔸(Fin r; Spec (CommRingCat.of k)))) ∧
          ∀ (K : Type) [Field K] [Algebra k K]
            (x : AffineParameterOpenPoint k U K),
            P K (pointVector b
              { toPoint := x.toPoint ≫ U.ι
                commutes := x.commutes }) :=
  Iff.rfl

end AlgebraicGeometry.LinearSystem
