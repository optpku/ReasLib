/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.EpiMono
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Principal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Topology.IrreducibleCloseds.Soberification.Basic
public import ReasLib.Topology.Noetherian.Basic
import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField.Units
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.Finiteness
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Fundamental
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ClassGroup
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.RegularMeromorphicSection
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Pullback.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.OrderOfVanishing.MeromorphicSection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Lattice
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme
public import ReasLib.AlgebraicGeometry.ChowGroup.Dedekind.ExteriorProduct

/-!
# Fiber products and exterior product grading over a Dedekind base

The product of two schemes in `Over S` is a fiber product over `S`. This
module constructs the canonical isomorphism from a scheme given by a
pullback square over `S` to that product and identifies its composites with
the two projections.

For the exterior product used in the Dedekind cap construction, the
grading identity `(1 - p) + n - 1 = n - p` gives the output degree for
a degree-`p` cap on a class of degree `n`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Set
open scoped Classical

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.Dedekind

/-- The canonical morphism from a scheme over `S` to the identity object over `S`. -/
def baseMap {S : Scheme.{u}} (X : Over S) : X ⟶ Over.mk (𝟙 S) :=
  Over.homMk X.hom

/-- The underlying scheme morphism of `baseMap X` is the structure morphism of `X`. -/
theorem baseMap_left {S : Scheme.{u}} (X : Over S) :
    (baseMap X).left = X.hom := rfl

/-- The product projections over `S` form a pullback square against the structure maps
to the identity object over `S`. -/
theorem productIsPullback {S : Scheme.{u}} (X : Over S) {Y : Over S}
    (g : Y ⟶ Over.mk (𝟙 S)) :
    IsPullback ((Limits.prod.fst : X ⨯ Y ⟶ X).left)
      ((Limits.prod.snd : X ⨯ Y ⟶ Y).left) (baseMap X).left g.left := by
  have hg : g.left = Y.hom :=
    (Category.comp_id (g.left : Y.left ⟶ S)).symm.trans g.w
  rw [hg]
  exact Over.isPullback_of_binaryFan_isLimit
    (BinaryFan.mk (Limits.prod.fst : X ⨯ Y ⟶ X) (Limits.prod.snd : X ⨯ Y ⟶ Y))
    (prodIsProd X Y)

/-- The canonical pullback comparison with `X ⨯ Y` respects the structure maps to `S`. -/
theorem productIsoOfIsPullback_hom_base
    {S : Scheme.{u}} (X : Over S) {X' Y : Over S}
    (i : X' ⟶ X) (f' : X' ⟶ Y) (g : Y ⟶ Over.mk (𝟙 S))
    (square : IsPullback i.left f'.left (baseMap X).left g.left) :
    (square.isoIsPullback X.left Y.left (productIsPullback X g)).hom ≫
        (X ⨯ Y).hom = X'.hom := by
  rw [← (Limits.prod.fst : X ⨯ Y ⟶ X).w, ← Category.assoc]
  simp

/-- The canonical isomorphism from a displayed cartesian representative over `S` to
the product representative, with maps supplied by the product and the input square. -/
noncomputable def productIsoOfIsPullback
    {S : Scheme.{u}} (X : Over S) {X' Y : Over S}
    (i : X' ⟶ X) (f' : X' ⟶ Y) (g : Y ⟶ Over.mk (𝟙 S))
    (square : IsPullback i.left f'.left (baseMap X).left g.left) :
    X' ≅ X ⨯ Y where
  hom := Limits.prod.lift i f'
  inv := Over.homMk
    (square.lift (Limits.prod.fst : X ⨯ Y ⟶ X).left
      (Limits.prod.snd : X ⨯ Y ⟶ Y).left (productIsPullback X g).w) (by
        rw [← i.w, ← Category.assoc, square.lift_fst]
        exact (Limits.prod.fst : X ⨯ Y ⟶ X).w)
  hom_inv_id := by
    apply Over.OverMorphism.ext
    apply square.hom_ext
    · simpa only [Over.comp_left, Over.homMk_left, Over.id_left, Category.assoc,
        IsPullback.lift_fst, Category.id_comp] using
        congrArg (fun h : X' ⟶ X ↦ h.left) (Limits.prod.lift_fst i f')
    · simpa only [Over.comp_left, Over.homMk_left, Over.id_left, Category.assoc,
        IsPullback.lift_snd, Category.id_comp] using
        congrArg (fun h : X' ⟶ Y ↦ h.left) (Limits.prod.lift_snd i f')
  inv_hom_id := by
    apply Limits.prod.hom_ext
    · apply Over.OverMorphism.ext
      simp only [Category.assoc, Limits.prod.lift_fst, Category.id_comp, Over.comp_left,
        Over.homMk_left, IsPullback.lift_fst]
    · apply Over.OverMorphism.ext
      simp only [Category.assoc, Limits.prod.lift_snd, Category.id_comp, Over.comp_left,
        Over.homMk_left, IsPullback.lift_snd]

/-- The product comparison followed by the first projection is the given map to `X`. -/
theorem productIsoOfIsPullback_hom_fst
    {S : Scheme.{u}} (X : Over S) {X' Y : Over S}
    (i : X' ⟶ X) (f' : X' ⟶ Y) (g : Y ⟶ Over.mk (𝟙 S))
    (square : IsPullback i.left f'.left (baseMap X).left g.left) :
    (productIsoOfIsPullback X i f' g square).hom ≫ Limits.prod.fst = i :=
  Limits.prod.lift_fst i f'

/-- The product comparison followed by the second projection is the given map to `Y`. -/
theorem productIsoOfIsPullback_hom_snd
    {S : Scheme.{u}} (X : Over S) {X' Y : Over S}
    (i : X' ⟶ X) (f' : X' ⟶ Y) (g : Y ⟶ Over.mk (𝟙 S))
    (square : IsPullback i.left f'.left (baseMap X).left g.left) :
    (productIsoOfIsPullback X i f' g square).hom ≫ Limits.prod.snd = f' :=
  Limits.prod.lift_snd i f'

/-- The grading identity for the Dedekind exterior product defining a degree-`p` cap. -/
theorem exteriorProductDegree (p n : ℤ) : (1 - p) + n - 1 = n - p := by
  omega

end AlgebraicGeometry.BivariantClass.Dedekind
