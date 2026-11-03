/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import ReasLib.AlgebraicGeometry.GroupoidScheme.InvariantSpectrum.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.GroupoidScheme.InvariantSpectrum.Quotient
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.Representability
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Subcanonical

/-!
# Affine quotients of finite locally free groupoid schemes

The spectrum of invariant global functions carries the canonical quotient map and
represents the fppf quotient of an affine finite locally free equivalence relation.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

set_option backward.isDefEq.respectTransparency false in
/-- A groupoid scheme with monic `(t, s)` is an internal equivalence relation. -/
theorem isEquivalenceRelation_of_mono {S : Scheme.{u}} (P : GroupoidScheme S)
    [Mono P.toPreRelation.hom.left] : IsEquivalenceRelation P.t P.s := by
  letI : Mono (prod.lift P.t P.s) :=
    Over.mono_of_mono_left P.toPreRelation.hom
  refine ⟨⟨{
    right_cancellation := ?_
    r := P.e
    reflexivity₁ := P.identity_target
    reflexivity₂ := P.identity_source
    s := P.i
    symmetry₁ := P.inverse_target
    symmetry₂ := P.inverse_source
    c := pullback.cone P.s P.t
    isLimit := pullback.isLimit P.s P.t
    t := P.c
    transitivity₁ := P.comp_target
    transitivity₂ := P.comp_source
  }⟩⟩
  intro T f g ht hs
  apply (cancel_mono (prod.lift P.t P.s)).mp
  apply prod.hom_ext
  · simpa only [Category.assoc, prod.lift_fst] using ht
  · simpa only [Category.assoc, prod.lift_snd] using hs

/-- The ring homomorphism on global sections induced by the target map. -/
def objectQuotientTargetHom {S : Scheme.{u}} (P : GroupoidScheme S) :
    (Γ(P.U.left, ⊤) : Type u) →+* (Γ(P.R.left, ⊤) : Type u) :=
  CommRingCat.Hom.hom P.t.left.appTop

/-- The spectrum of global functions equalized by the target and source maps. -/
def objectQuotient {S : Scheme.{u}} (P : GroupoidScheme S) : Scheme.{u} :=
  Spec (CommRingCat.of ((objectQuotientTargetHom P).eqLocus
    (CommRingCat.Hom.hom P.s.left.appTop)))

/-- The object quotient is the spectrum of the invariant equalizer subring. -/
theorem objectQuotient_eq {S : Scheme.{u}} (P : GroupoidScheme S) :
    objectQuotient P = Spec (CommRingCat.of ((objectQuotientTargetHom P).eqLocus
      (CommRingCat.Hom.hom P.s.left.appTop))) := rfl

/-- The canonical projection to the spectrum of invariant global functions. -/
def objectQuotientProjection {S : Scheme.{u}} (P : GroupoidScheme S)
    [IsAffine P.U.left] : P.U.left ⟶ objectQuotient P :=
  P.U.left.isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom ((objectQuotientTargetHom P).eqLocus
      (CommRingCat.Hom.hom P.s.left.appTop)).subtype)

end AlgebraicGeometry.GroupoidScheme
