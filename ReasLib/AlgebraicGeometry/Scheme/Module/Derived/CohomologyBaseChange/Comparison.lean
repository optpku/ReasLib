/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Composition
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Homology
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Pushout.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.PullbackStalk
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition.ExactFirst
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.AffinePullback.Ambient
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor

/-!
# Local data for comparison in cohomology base change

For ring maps `R → A` and `R → R'`, this module defines the coefficient ring
`A ⊗[R] R'` and its two structure maps. It also gives restriction of scalars
for derived target sections over `R'`.

In a cartesian square of schemes, the base-change stalk map uses commutativity
of the square to identify the two images of a point over the original base.
`AffineBaseChangeChart` records compatible affine opens on the four schemes,
with the open on the pullback given by the intersection of the two inverse
images.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Functor.LeftDerived.Homotopy.Composition
open CategoryTheory.ModuleCat.Pushout.DerivedExtension
open AlgebraicGeometry.Scheme.Modules.Hom
open AlgebraicGeometry.RingedSpace.ModuleDerived
open scoped AlgebraicGeometry
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- The tensor-product coefficient ring attached to two maps of commutative rings with
common source. -/
noncomputable def baseChangeRing (R A R' : CommRingCat.{u})
    (toA : R ⟶ A) (toR' : R ⟶ R') : CommRingCat.{u} :=
  -- Local instance justification (noncanonical choice): these explicit ring maps determine
  -- the two scalar structures used only to form their tensor product.
  let _ : Algebra R A := toA.hom.toAlgebra
  -- Local instance justification (noncanonical choice): this is the second explicit scalar
  -- structure belonging to the same tensor-product construction.
  let _ : Algebra R R' := toR'.hom.toAlgebra
  CommRingCat.of (A ⊗[R] R')

/-- The right tensor-factor map into the pointwise tensor-product coefficient ring. -/
noncomputable def baseChangeRingRightMap
    (R A R' : CommRingCat.{u}) (toA : R ⟶ A) (toR' : R ⟶ R') :
    R' ⟶ baseChangeRing R A R' toA toR' :=
  -- Local instance justification (noncanonical choice): the two displayed ring maps determine
  -- the tensor-product coefficient ring and its right-factor inclusion.
  let _ : Algebra R A := toA.hom.toAlgebra
  -- Local instance justification (noncanonical choice): the second displayed ring map fixes the
  -- right tensor-factor scalar structure.
  let _ : Algebra R R' := toR'.hom.toAlgebra
  CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : R' →ₐ[R] A ⊗[R] R').toRingHom

/-- The left tensor-factor map into the pointwise tensor-product coefficient ring. -/
noncomputable def baseChangeRingLeftMap
    (R A R' : CommRingCat.{u}) (toA : R ⟶ A) (toR' : R ⟶ R') :
    A ⟶ baseChangeRing R A R' toA toR' :=
  -- Local instance justification (noncanonical choice): the two displayed ring maps determine
  -- the tensor-product coefficient ring and its left-factor inclusion.
  let _ : Algebra R A := toA.hom.toAlgebra
  -- Local instance justification (noncanonical choice): the second displayed ring map fixes the
  -- right tensor-factor scalar structure.
  let _ : Algebra R R' := toR'.hom.toAlgebra
  CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] R').toRingHom

namespace DerivedBaseChangeModel

end DerivedBaseChangeModel

/-- Derived target sections over `A'`, viewed over the changed base ring `R'`. -/
noncomputable def affineTargetSections
    (R' A' : CommRingCat.{u}) (toTarget : R' ⟶ A')
    (K' : DerivedCategory (ModuleCat.{u} A')) : DerivedCategory (ModuleCat.{u} R') :=
  (ModuleCat.derivedRestrictionOfScalars toTarget.hom).obj K'

namespace AffineBaseChangeComparison

end AffineBaseChangeComparison

namespace AffineTargetLinearComparison

end AffineTargetLinearComparison

/-- The map `𝒪_{S,f(g'(x'))} ⟶ 𝒪_{S',f'(x')}` induced by `g`, with its source transported
along the pointwise equality supplied by the cartesian square. -/
noncomputable def baseChangeStalkMap
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (x' : X') :
    S.presheaf.stalk (f (g' x')) ⟶ S'.presheaf.stalk (f' x') :=
  (S.presheaf.stalkCongr (.of_eq
    (congrArg (fun k : X' ⟶ S ↦ k x') sq.w))).hom ≫ g.stalkMap (f' x')

/-- The right tensor-factor map for the stalk square at `x'`. -/
noncomputable def pointBaseChangeRightMap
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (x' : X') :
    S'.presheaf.stalk (f' x') ⟶
      baseChangeRing (S.presheaf.stalk (f (g' x'))) (X.presheaf.stalk (g' x'))
        (S'.presheaf.stalk (f' x')) (f.stalkMap (g' x'))
        (baseChangeStalkMap g' f' f g sq x') :=
  -- Local instance justification (noncanonical choice): the stalk map of `f` fixes the left
  -- tensor-factor scalar structure at `x'`.
  let _ : Algebra (S.presheaf.stalk (f (g' x')))
      (X.presheaf.stalk (g' x')) := (f.stalkMap (g' x')).hom.toAlgebra
  -- Local instance justification (noncanonical choice): the transported stalk map of `g`
  -- fixes the right tensor-factor scalar structure at `x'`.
  let _ : Algebra (S.presheaf.stalk (f (g' x')))
      (S'.presheaf.stalk (f' x')) :=
    (baseChangeStalkMap g' f' f g sq x').hom.toAlgebra
  CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight :
      S'.presheaf.stalk (f' x') →ₐ[S.presheaf.stalk (f (g' x'))]
        X.presheaf.stalk (g' x') ⊗[S.presheaf.stalk (f (g' x'))]
          S'.presheaf.stalk (f' x')).toRingHom

/-- A compatible affine quadruple for a cartesian square of schemes. -/
structure AffineBaseChangeChart.{v}
    {X' X S' S : Scheme.{v}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) where
  V : S.affineOpens
  U : X.affineOpens
  V' : S'.affineOpens
  U' : X'.affineOpens
  mapU : U ≤ f ⁻¹ᵁ V
  mapV' : V' ≤ g ⁻¹ᵁ V
  pullback_eq : (U' : X'.Opens) =
    g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)

namespace AffineBaseChangeChart

/-- Construct a compatible affine chart from its four affine opens and compatibility data. -/
noncomputable def of
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (V : S.affineOpens) (U : X.affineOpens) (V' : S'.affineOpens)
    (U' : X'.affineOpens) (mapU : U ≤ f ⁻¹ᵁ V) (mapV' : V' ≤ g ⁻¹ᵁ V)
    (pullback_eq : (U' : X'.Opens) =
      g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)) :
    AffineBaseChangeChart g' f' f g where
  V := V
  U := U
  V' := V'
  U' := U'
  mapU := mapU
  mapV' := mapV'
  pullback_eq := pullback_eq

end AffineBaseChangeChart

/-- The affine open presented by the fiber-product equation of a compatible chart. -/
def AffineBaseChangeChart.inducedU'
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (c : AffineBaseChangeChart g' f' f g) : X'.affineOpens :=
  ⟨g' ⁻¹ᵁ (c.U : X.Opens) ⊓ f' ⁻¹ᵁ (c.V' : S'.Opens),
    c.pullback_eq ▸ c.U'.2⟩

namespace CohomologyBaseChangeComparison

end CohomologyBaseChangeComparison

namespace CohomologyBaseChangeLocalizationModel

end CohomologyBaseChangeLocalizationModel

namespace CohomologyBaseChangeModel

end CohomologyBaseChangeModel

end AlgebraicGeometry.Scheme.DerivedQCoh

end
