/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Termwise.Minus.Localization
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Predicate
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Left
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-Above Termwise Models with a Variable Bound

This leaf packages quasi-isomorphisms from `Minus.TermsIn P` as Mathlib left resolutions.  Unlike
the fixed-bound owner in `BoundedAboveReplacement.Resolution`, the cutoff is not part of the data;
the model merely carries the canonical bounded-above structure.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex.Minus.TermsIn

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A] [CategoryWithHomology A]

/-- Quasi-isomorphisms between bounded-above termwise-`P` models, detected by their underlying
cochain maps. -/
@[stacks 05T7 "quasi-isomorphisms between bounded-above termwise models"]
abbrev quasiIso (P : ObjectProperty A) : MorphismProperty (Minus.TermsIn P) :=
  (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).inverseImage (ι P)

/-- The localizer morphism induced by the inclusion of bounded-above termwise-`P` complexes. -/
@[stacks 05T7 "localizer morphism for bounded-above termwise models"]
abbrev localizer (P : ObjectProperty A) :
    LocalizerMorphism (quasiIso P)
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) :=
  (localizerOnMinus A P).comp (Minus.localizer A)

/-- A quasi-isomorphism from a bounded-above complex whose terms satisfy `P` to `K`. -/
@[stacks 05T7 "variable-upper-bound property-indexed resolution"]
abbrev QuasiIsoFrom (P : ObjectProperty A) (K : CochainComplex A ℤ) :=
  (localizer P).LeftResolution K

namespace QuasiIsoFrom

variable {P : ObjectProperty A} {K : CochainComplex A ℤ}

/-- Construct a bounded-above termwise left model from explicit comparison data. -/
def mk (M : Minus.TermsIn P) (f : (M : CochainComplex A ℤ) ⟶ K) (hf : QuasiIso f) :
    QuasiIsoFrom P K where
  X₁ := M
  w := f
  hw := hf

/-- The bundled bounded-above termwise model. -/
abbrev model (R : QuasiIsoFrom P K) : Minus.TermsIn P :=
  LocalizerMorphism.LeftResolution.model R

/-- The cochain complex underlying a bounded-above termwise left model. -/
abbrev complex (R : QuasiIsoFrom P K) : CochainComplex A ℤ :=
  (Minus.TermsIn.ι P).obj R.model

/-- The quasi-isomorphic comparison from the left model to the original complex. -/
abbrev comparison (R : QuasiIsoFrom P K) : R.complex ⟶ K :=
  LocalizerMorphism.LeftResolution.comparison R

/-- Conventional name for the comparison from a bounded-above left model. -/
abbrev π (R : QuasiIsoFrom P K) : R.complex ⟶ K :=
  R.comparison

/-- A bounded-above left model coerces to its bundled termwise model. -/
instance : CoeOut (QuasiIsoFrom P K) (Minus.TermsIn P) where
  coe R := R.model

/-- A bounded-above left model coerces to its bundled bounded-above complex. -/
instance : CoeOut (QuasiIsoFrom P K) (Minus A) where
  coe R := R.model

/-- A bounded-above left model coerces to its underlying cochain complex. -/
instance : CoeOut (QuasiIsoFrom P K) (CochainComplex A ℤ) where
  coe R := R.complex

/-- The morphism of bundled models underlying a morphism of left resolutions. -/
abbrev modelHom {R S : QuasiIsoFrom P K} (f : R ⟶ S) : R.model ⟶ S.model :=
  LocalizerMorphism.LeftResolution.modelHom f

/-- The cochain map underlying a morphism of bounded-above left resolutions. -/
abbrev hom {R S : QuasiIsoFrom P K} (f : R ⟶ S) : R.complex ⟶ S.complex :=
  LocalizerMorphism.LeftResolution.hom f

end QuasiIsoFrom

end CochainComplex.Minus.TermsIn

