/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.Topology.KrullDimension.Local
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Germ
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Basic
public import Mathlib.RingTheory.QuasiFinite.Basic
public import ReasLib.RingTheory.KrullDimension.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Fiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocalAt
public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.ResidueFieldTrdeg
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback.OverMap
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Spreading a fibre isomorphism of contraction targets

If two morphisms of curve families over a scheme agree up to a fibre
isomorphism, and one of them is a cohomological contraction on that fibre,
then the fibre isomorphism spreads to an isomorphism of families over an
open neighbourhood of the point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace Spaces
namespace Curves

/-- An isomorphism `e` of restricted families over an open `U` recovers the
given fibre isomorphism `e_s` after every factorization of
`Spec κ(s) ⟶ S` through `U`. -/
def restrictsToFiberIso {S : Scheme.{u}} {Y1 Y2 : AlgebraicSpace S}
    {g1 : Y1 ⟶ ofOver (Over.mk (𝟙 S))} {g2 : Y2 ⟶ ofOver (Over.mk (𝟙 S))}
    {U : S.Opens} {s : S}
    (e : pullback g1 (openι U) ≅ pullback g2 (openι U))
    (h_over : e.hom ≫ pullback.snd g2 (openι U) = pullback.snd g1 (openι U))
    (e_s :
      pullback g1 (ofOverHomMk (S.fromSpecResidueField s) (Category.comp_id _)) ≅
        pullback g2 (ofOverHomMk (S.fromSpecResidueField s) (Category.comp_id _))) :
    Prop :=
  ∀ (σ : ofOver (Over.mk (S.fromSpecResidueField s)) ⟶ ofOver (Over.mk U.ι))
    (hσ : σ ≫ openι U =
      ofOverHomMk (S.fromSpecResidueField s) (Category.comp_id _)),
    (pullbackLeftPullbackSndIso g1 (openι U) σ).hom ≫
        (pullback.congrHom (Eq.refl g1) hσ).hom ≫ e_s.hom =
      overMap e.hom h_over σ ≫
        (pullbackLeftPullbackSndIso g2 (openι U) σ).hom ≫
          (pullback.congrHom (Eq.refl g2) hσ).hom

/-- `restrictsToFiberIso e h_over e_s` holds if and only if every
factorization of `Spec κ(s) ⟶ S` through `U` recovers `e_s` from `e`
after pasting and `pullback.congrHom`. -/
theorem restrictsToFiberIso_iff {S : Scheme.{u}} {Y1 Y2 : AlgebraicSpace S}
    {g1 : Y1 ⟶ ofOver (Over.mk (𝟙 S))} {g2 : Y2 ⟶ ofOver (Over.mk (𝟙 S))}
    {U : S.Opens} {s : S}
    (e : pullback g1 (openι U) ≅ pullback g2 (openι U))
    (h_over : e.hom ≫ pullback.snd g2 (openι U) = pullback.snd g1 (openι U))
    (e_s :
      pullback g1 (ofOverHomMk (S.fromSpecResidueField s) (Category.comp_id _)) ≅
        pullback g2 (ofOverHomMk (S.fromSpecResidueField s) (Category.comp_id _))) :
    restrictsToFiberIso e h_over e_s ↔
      ∀ (σ : ofOver (Over.mk (S.fromSpecResidueField s)) ⟶ ofOver (Over.mk U.ι))
        (hσ : σ ≫ openι U =
          ofOverHomMk (S.fromSpecResidueField s) (Category.comp_id _)),
        (pullbackLeftPullbackSndIso g1 (openι U) σ).hom ≫
            (pullback.congrHom (Eq.refl g1) hσ).hom ≫ e_s.hom =
          overMap e.hom h_over σ ≫
            (pullbackLeftPullbackSndIso g2 (openι U) σ).hom ≫
              (pullback.congrHom (Eq.refl g2) hσ).hom :=
  Iff.rfl

end Curves
end Spaces
end AlgebraicGeometry.AlgebraicSpace
