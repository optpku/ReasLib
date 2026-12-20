/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution
public import ReasLib.Algebra.Homology.HomologicalComplex.MonoEpi
public import ReasLib.Algebra.Homology.HomologicalComplex.QuasiIso.MonoEpi
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Resolution.Right.Monotonicity
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Monomorphic Quasi-Isomorphic Models with a Fixed Lower Bound

This file refines fixed-lower-bound right models by requiring the comparison to be a
monomorphism in the category of complexes.  Degreewise monomorphisms are exposed as a derived
API when the ambient category has pullbacks.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex.StrictlyGE.TermsIn.QuasiIsoTo

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A] [CategoryWithHomology A]

/-- A monomorphic quasi-isomorphism from `K` to a complex strictly bounded below at `a` whose
terms satisfy `P`.  The denominator is the intersection of quasi-isomorphisms and categorical
monomorphisms. -/
@[stacks 05T6 "monomorphic fixed-lower-bound property-indexed resolution"]
abbrev Mono (P : ObjectProperty A) (a : ℤ) (K : CochainComplex A ℤ) :=
  ObjectProperty.RightResolution (CochainComplex.StrictlyGE.termsIn P a)
    (HomologicalComplex.quasiIsoMono A (ComplexShape.up ℤ)) K

namespace Mono

variable {P : ObjectProperty A} {a : ℤ} {K : CochainComplex A ℤ}

/-- Construct a monomorphic fixed-lower-bound model from explicit comparison data. -/
def mk (M : CochainComplex.StrictlyGE.TermsIn P a) (f : K ⟶ M.obj)
    (hf : QuasiIso f) (hm : _root_.CategoryTheory.Mono f) : QuasiIsoTo.Mono P a K :=
  ObjectProperty.RightResolution.mk M f ⟨hf, hm⟩

/-- The bundled fixed-lower-bound termwise model. -/
abbrev model (R : QuasiIsoTo.Mono P a K) : CochainComplex.StrictlyGE.TermsIn P a :=
  ObjectProperty.RightResolution.model R

/-- The cochain complex underlying a monomorphic right model. -/
abbrev complex (R : QuasiIsoTo.Mono P a K) : CochainComplex A ℤ :=
  ObjectProperty.RightResolution.object R

/-- The monomorphic quasi-isomorphism from the original complex to the model. -/
abbrev comparison (R : QuasiIsoTo.Mono P a K) : K ⟶ R.complex :=
  ObjectProperty.RightResolution.comparison R

/-- Conventional name for the comparison into a monomorphic right model. -/
abbrev ι (R : QuasiIsoTo.Mono P a K) : K ⟶ R.complex :=
  R.comparison

/-- A monomorphic fixed-lower-bound right model coerces to its underlying complex. -/
instance : CoeOut (QuasiIsoTo.Mono P a K) (CochainComplex A ℤ) where
  coe R := R.complex

/-- The bundled model map underlying a morphism of monomorphic fixed-bound right resolutions. -/
abbrev modelHom {R S : QuasiIsoTo.Mono P a K} (f : R ⟶ S) : R.model ⟶ S.model :=
  ObjectProperty.RightResolution.modelHom f

/-- The cochain map underlying a morphism of monomorphic fixed-bound right resolutions. -/
abbrev hom {R S : QuasiIsoTo.Mono P a K} (f : R ⟶ S) : R.complex ⟶ S.complex :=
  ObjectProperty.RightResolution.hom f

namespace toQuasiIsoTo

end toQuasiIsoTo

end Mono

end CochainComplex.StrictlyGE.TermsIn.QuasiIsoTo

