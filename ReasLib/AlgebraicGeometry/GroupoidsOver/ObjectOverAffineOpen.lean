/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.DeformationSituation
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Lifts

/-! # Objects over spectra in a fixed affine chart -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

/-- An object over the spectrum of an algebra in a chosen affine open of the base. -/
structure ObjectOverAffineOpen (X : GroupoidsOver S) where
  /-- The ring of the affine chart. -/
  base : CommRingCat.{u}
  /-- The coefficient algebra over the chart. -/
  coefficient : CommAlgCat.{u} base
  /-- The immersion defining the affine chart. -/
  openImmersion : Spec base ⟶ S
  /-- The chart is open. -/
  isOpenImmersion : IsOpenImmersion openImmersion
  /-- The structure morphism of the coefficient spectrum. -/
  toS : Spec (CommRingCat.of coefficient) ⟶ S
  /-- The coefficient spectrum factors through the chosen chart. -/
  factor : Spec.map (CommRingCat.ofHom (algebraMap base coefficient)) ≫ openImmersion = toS
  /-- The object of the total category. -/
  obj : X.total
  /-- The object lies over the coefficient spectrum. -/
  over_obj : X.p.obj obj = Over.mk toS

namespace ObjectOverAffineOpen

variable {X : GroupoidsOver S}

/-- The underlying coefficient ring. -/
abbrev carrier (ξ : ObjectOverAffineOpen X) : Type u := ξ.coefficient

/-- The canonical algebra structure of the coefficient ring over the chart. -/
abbrev algebra (ξ : ObjectOverAffineOpen X) : Algebra ξ.base ξ.carrier :=
  ξ.coefficient.algebra

/-- The chart as a dependent pair of its ring and immersion. -/
abbrev chart (ξ : ObjectOverAffineOpen X) : Σ Λ : CommRingCat.{u}, Spec Λ ⟶ S :=
  ⟨ξ.base, ξ.openImmersion⟩

/-- The object over the coefficient spectrum, forgetting the chosen chart. -/
abbrev toObjectOverSpec (ξ : ObjectOverAffineOpen X) : ObjectOverSpec X where
  toCommRingCat := CommRingCat.of ξ.coefficient
  toS := ξ.toS
  mapsIntoAffineOpen :=
    ⟨Spec ξ.base, inferInstance, ξ.openImmersion, ξ.isOpenImmersion,
      Spec.map (CommRingCat.ofHom (algebraMap ξ.base ξ.coefficient)), ξ.factor⟩
  obj := ξ.obj
  over_obj := ξ.over_obj

/-- Equip an object over a spectrum with a chosen affine chart and algebra factorization. -/
def of (ξ : ObjectOverSpec X) (base : Type u) [CommRing base]
    (openImmersion : Spec (CommRingCat.of base) ⟶ S) [IsOpenImmersion openImmersion]
    [Algebra base ξ.carrier]
    (factor : Spec.map (CommRingCat.ofHom (algebraMap base ξ.carrier)) ≫
      openImmersion = ξ.toS) : ObjectOverAffineOpen X where
  base := CommRingCat.of base
  coefficient := CommAlgCat.of base ξ.carrier
  openImmersion := openImmersion
  isOpenImmersion := inferInstance
  toS := ξ.toS
  factor := factor
  obj := ξ.obj
  over_obj := ξ.over_obj

/-- The chart-to-coefficient algebra map as a bundled ring morphism. -/
abbrev algebraHom (ξ : ObjectOverAffineOpen X) :
    ξ.base ⟶ CommRingCat.of ξ.carrier :=
  CommRingCat.ofHom (algebraMap ξ.base ξ.carrier)

/-- A restriction arrow along a ring map between objects in the same affine chart. -/
structure Hom (ξ η : ObjectOverAffineOpen X)
    extends ObjectOverSpec.Hom ξ.toObjectOverSpec η.toObjectOverSpec where
  /-- Equality of the complete affine charts. -/
  chartEq : η.chart = ξ.chart

/-- The equality of the chart rings induced by equality of complete charts. -/
abbrev Hom.baseEq {ξ η : ObjectOverAffineOpen X} (f : Hom ξ η) : η.base = ξ.base :=
  congrArg Sigma.fst f.chartEq

/-- The target coefficient algebra transported to the common chart ring. -/
abbrev Hom.algebra {ξ η : ObjectOverAffineOpen X} (f : Hom ξ η) :
    Algebra ξ.base η.carrier := f.baseEq ▸ η.algebra

/-- The structure map from the common chart ring to the target coefficient ring. -/
def Hom.algebraHom {ξ η : ObjectOverAffineOpen X} (f : Hom ξ η) :
    ξ.base ⟶ CommRingCat.of η.carrier :=
  CommRingCat.ofHom (@algebraMap ξ.base η.carrier _ _ f.algebra)

/-- The target structure morphism factors through the common affine chart. -/
theorem Hom.sourceFactor {ξ η : ObjectOverAffineOpen X} (f : Hom ξ η) :
    Spec.map f.algebraHom ≫ ξ.openImmersion = η.toS := by
  rcases ξ with ⟨R, A, i, hi, a, ha, x, hx⟩
  rcases η with ⟨T, B, j, hj, b, hb, y, hy⟩
  rcases f with ⟨f, h⟩
  dsimp [chart] at h
  cases h
  exact hb

end ObjectOverAffineOpen

namespace DeformationSituation

variable {X : GroupoidsOver S}

/-- A square-zero deformation situation over a chosen affine-open object. -/
structure OverAffine (ξ : ObjectOverAffineOpen X) where
  /-- The underlying square-zero deformation situation. -/
  situation : DeformationSituation X
  /-- Its object over the spectrum agrees with the chosen object. -/
  isOver : situation.toObjectOverSpec = ξ.toObjectOverSpec
  /-- The algebra structure on the extension ring over the chart ring. -/
  algebra : Algebra ξ.base situation.source
  /-- The extension spectrum factors through the same chart. -/
  sourceFactor : Spec.map (CommRingCat.ofHom
      (@algebraMap ξ.base situation.source _ _ algebra)) ≫
        ξ.openImmersion = situation.sourceToS

end DeformationSituation

end AlgebraicGeometry.GroupoidsOver
