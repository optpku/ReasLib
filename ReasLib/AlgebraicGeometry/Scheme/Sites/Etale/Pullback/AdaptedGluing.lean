/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/- Bounded chart/gluing construction for small étale base change.
   Public migration proposal; native validation remains a MAIN gate. -/
module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback.BoundedGeometry

/-!
# Affine charts for small étale base change

Given an arrow from an étale object over `T` to the base change of an
étale object `U` over `S`, a chart family models an affine open of `U`
around the image of each source point. Each chart model is identified
with its open over `S`.

The union of the chosen opens contains the image in `U` and is covered
by those opens. The module constructs the chart maps into this union,
describes pairwise overlaps as open preimages, and forms triple
overlaps by pullback.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Etale.PullbackBounds.AdaptedGluing

/-- Input from a chart encoder. The index and the target opens are fixed before
forming their union. `overS` anchors each supplied model to its coded base map. -/
structure Family {S T U : Scheme.{u}} (B : BaseAtlas S)
    {f : T ⟶ S} {V : T.Etale} {g : U ⟶ S} [Etale g]
    (C : EtaleCommaInput f V g) : Type u where
  W : SourceIndex V → U.Opens
  affine : ∀ x, IsAffineOpen (W x)
  baseIndex : SourceIndex V → S.carrier
  code : ∀ x, ChartCode B (baseIndex x)
  theta : ∀ x, chartScheme (code x) ≅ (W x).toScheme
  overS : ∀ x, (theta x).hom ≫ (W x).ι ≫ g = chartToS (code x)
  containsProjection : ∀ x, (commaInputProjection C).base x ∈ W x

variable {S T U : Scheme.{u}} {B : BaseAtlas S}
variable {f : T ⟶ S} {V : T.Etale} {g : U ⟶ S} [Etale g]
variable {C : EtaleCommaInput f V g}

abbrev X (Q : Family B C) (x : SourceIndex V) : Scheme.{u} :=
  chartScheme (Q.code x)

def selection (Q : Family B C) : AffineChartSelection C where
  chartOpen := Q.W
  chartAffine := Q.affine
  containsProjection := Q.containsProjection

theorem unionLaw (Q : Family B C) : imageContainingUnionLaw C (selection Q) := by
  intro x
  exact (le_iSup Q.W x) (Q.containsProjection x)

def chartMap (Q : Family B C) (x : SourceIndex V) : X Q x ⟶ U :=
  (Q.theta x).hom ≫ (Q.W x).ι

instance chartMap_openImmersion (Q : Family B C) (x : SourceIndex V) :
    IsOpenImmersion (chartMap Q x) := by
  dsimp [chartMap]
  infer_instance

def overlap (Q : Family B C) (x y : SourceIndex V) : (X Q x).Opens :=
  chartMap Q x ⁻¹ᵁ Q.W y

def overlapMap (Q : Family B C) (x y : SourceIndex V) :
    (overlap Q x y).toScheme ⟶ U :=
  (overlap Q x y).ι ≫ chartMap Q x

instance overlapMap_openImmersion (Q : Family B C) (x y : SourceIndex V) :
    IsOpenImmersion (overlapMap Q x y) := by
  dsimp [overlapMap]
  infer_instance

theorem overlap_self (Q : Family B C) (x : SourceIndex V) :
    overlap Q x x = ⊤ := by
  simp only [overlap, chartMap, Scheme.Hom.comp_preimage,
    Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top]

/-- This uses the native top-open inverse, not an admitted IsIso. -/
theorem self_inclusion_isIso (Q : Family B C) (x : SourceIndex V) :
    IsIso ((overlap Q x x).ι) := by
  rw [overlap_self]
  change IsIso ((⊤ : (X Q x).Opens).ι)
  exact (inferInstance : IsIso (X Q x).topIso.hom)

abbrev Triple (Q : Family B C) (x y z : SourceIndex V) : Scheme.{u} :=
  pullback ((overlap Q x y).ι) ((overlap Q x z).ι)

abbrev Union (Q : Family B C) : Scheme.{u} :=
  (imageContainingUnion C (selection Q)).toScheme

def unionCover (Q : Family B C) : (Union Q).OpenCover :=
  Scheme.Opens.iSupOpenCover Q.W

def toUnionChart (Q : Family B C) (x : SourceIndex V) : X Q x ⟶ Union Q :=
  (Q.theta x).hom ≫ U.homOfLE (le_iSup Q.W x)

end AlgebraicGeometry.Scheme.Etale.PullbackBounds.AdaptedGluing
