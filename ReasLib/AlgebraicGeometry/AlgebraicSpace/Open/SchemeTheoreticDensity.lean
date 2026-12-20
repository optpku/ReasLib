/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeTheoreticImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import Mathlib.Data.List.TFAE
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Scheme-theoretic density of open subspaces

An open immersion into an algebraic space is scheme-theoretically dense if every
pullback to an étale scheme chart is scheme-theoretically dominant, so the resulting
open subscheme has the whole chart as its scheme-theoretic closure.

The module also defines `SchemeTheoreticDensity.forallEtale`, the condition that the
inverse-image inclusion is scheme-theoretically dominant after pullback along every
étale morphism of algebraic spaces into the ambient space.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Open

variable {S : Scheme.{u}} {Y V : AlgebraicSpace S}

/-- An open subspace is scheme-theoretically dense if its pullback to every étale scheme
chart, in every scheme representation of that pullback, is scheme-theoretically dominant. -/
def IsSchemeTheoreticallyDense (ι : V ⟶ Y) : Prop :=
  ∀ (U : SmallEtale.site Y) (W : Over S) (map : W ⟶ U.left)
    (toOpen : yoneda.obj W ⟶ V.functorOfPoints),
    IsPullback toOpen (yoneda.map map) (ι : V.functorOfPoints ⟶ Y.functorOfPoints) U.hom →
      AlgebraicGeometry.IsSchemeTheoreticallyDominant map.left

/-- Scheme-theoretic density is equivalent to scheme-theoretic dominance in each genuine
scheme pullback along an étale chart. -/
theorem isSchemeTheoreticallyDense_iff (ι : V ⟶ Y) :
    IsSchemeTheoreticallyDense ι ↔
      ∀ (U : SmallEtale.site Y) (W : Over S) (map : W ⟶ U.left)
        (toOpen : yoneda.obj W ⟶ V.functorOfPoints),
        IsPullback toOpen (yoneda.map map) (ι : V.functorOfPoints ⟶ Y.functorOfPoints) U.hom →
          AlgebraicGeometry.IsSchemeTheoreticallyDominant map.left := Iff.rfl

end AlgebraicGeometry.AlgebraicSpace.Open

namespace AlgebraicGeometry.AlgebraicSpace

namespace SchemeTheoreticDensity

variable {S : Scheme.{u}} {X U : AlgebraicSpace S} (ι : U ⟶ X) [IsOpenImmersion ι]

/-- For every étale morphism `φ : V ⟶ X` of algebraic spaces, the scheme-theoretic
closure of `openInverseImage φ ι` in `V` equals `V`. -/
def forallEtale : Prop :=
  ∀ {V : AlgebraicSpace S} (φ : V ⟶ X),
    Etale φ → IsSchemeTheoreticallyDominant (openInverseImageι φ ι)

/-- `forallEtale ι` means every étale preimage of `ι` is scheme-theoretically
dominant into its source. -/
theorem forallEtale_iff : forallEtale ι ↔
    ∀ (V : AlgebraicSpace S) (φ : V ⟶ X),
      Etale φ → IsSchemeTheoreticallyDominant (openInverseImageι φ ι) := by
  constructor
  · intro h V φ hφ
    exact h φ hφ
  · intro h V φ hφ
    exact h V φ hφ

namespace forallEtale

/-- A universal étale-preimage dominance condition witnesses `forallEtale ι`. -/
theorem of (h : ∀ {V : AlgebraicSpace S} (φ : V ⟶ X),
    Etale φ → IsSchemeTheoreticallyDominant (openInverseImageι φ ι)) :
    forallEtale ι := h

/-- Under `forallEtale ι`, the open inverse-image inclusion along any étale
morphism to `X` is scheme-theoretically dominant. -/
theorem spec (h : forallEtale ι) {V : AlgebraicSpace S} (φ : V ⟶ X)
    (hφ : Etale φ) : IsSchemeTheoreticallyDominant (openInverseImageι φ ι) :=
  h φ hφ

end forallEtale

namespace existsSurjectiveEtale

end existsSurjectiveEtale

end SchemeTheoreticDensity

end AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.AlgebraicSpace.Open

end AlgebraicGeometry.AlgebraicSpace.Open

namespace AlgebraicGeometry.AlgebraicSpace

/-- The inference-facing form of scheme-theoretic density of an open immersion is
the fact that its pullbacks to all étale scheme charts are scheme-theoretically dominant. -/
abbrev IsSchemeTheoreticallyDense {S : Scheme.{u}} {X U : AlgebraicSpace S}
    (ι : U ⟶ X) [IsOpenImmersion ι] : Prop :=
  Fact (Open.IsSchemeTheoreticallyDense ι)

namespace IsSchemeTheoreticallyDense

end IsSchemeTheoreticallyDense

end AlgebraicGeometry.AlgebraicSpace
