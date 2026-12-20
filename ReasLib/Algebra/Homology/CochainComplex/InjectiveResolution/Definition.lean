/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable

@[expose] public section

/-!
# Injective Resolutions of Cochain Complexes

This module defines injective resolutions at the cochain-complex level: a quasi-isomorphism
from a given cochain complex to a bounded-below complex of injective objects.

This is distinct from Mathlib's `InjectiveResolution` (which is for objects of abelian
categories). Here the source is already a cochain complex.  The property-neutral bounded-below
replacement layer is in `BoundedBelowReplacement`.

## Main definitions

* `CochainComplex.InjectivePlus` — bounded-below cochain complexes of injective objects.
* `CochainComplex.InjectiveResolution` — a quasi-iso from `K` to a bounded-below injective
  complex.

## Main results

* `CochainComplex.Plus.TermsIn.instIsKInjective` — a bounded-below complex of injectives
  is K-injective.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty

universe v u

namespace CochainComplex

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/-- The bounded-below cochain complexes whose terms are injective objects. -/
@[stacks 013I "bounded-below complexes of injective objects"]
abbrev InjectivePlus (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜] :=
  CochainComplex.Plus.TermsIn (isInjective 𝒜)

namespace InjectivePlus

/-- The canonical inclusion of bounded-below termwise-injective cochain
complexes into all cochain complexes. -/
@[stacks 013I "inclusion of bounded-below injective complexes"]
abbrev ι (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜] :
    InjectivePlus 𝒜 ⥤ CochainComplex 𝒜 ℤ :=
  Plus.TermsIn.ι (isInjective 𝒜)

end InjectivePlus

namespace Plus.TermsIn

end Plus.TermsIn

/-- An injective resolution of a cochain complex is Mathlib's right resolution along the
inclusion of bounded-below termwise-injective complexes and quasi-isomorphisms. -/
@[stacks 013I "bounded-below injective right resolution"]
abbrev InjectiveResolution (K : CochainComplex 𝒜 ℤ) :=
  Plus.TermsIn.QuasiIsoTo (isInjective 𝒜) K

namespace InjectiveResolution

/-- Construct an injective resolution from an explicit bounded-below injective complex and
quasi-isomorphism. -/
def mk {K : CochainComplex 𝒜 ℤ} (I : InjectivePlus 𝒜)
    (f : K ⟶ (I : CochainComplex 𝒜 ℤ)) (hf : QuasiIso f) : InjectiveResolution K :=
  Plus.TermsIn.QuasiIsoTo.mk I f hf

/-- The bounded-below injective model underlying an injective resolution. -/
abbrev model {K : CochainComplex 𝒜 ℤ} (I : InjectiveResolution K) : InjectivePlus 𝒜 :=
  Plus.TermsIn.QuasiIsoTo.model I

/-- The cochain complex underlying an injective resolution. -/
abbrev complex {K : CochainComplex 𝒜 ℤ} (I : InjectiveResolution K) :
    CochainComplex 𝒜 ℤ :=
  Plus.TermsIn.QuasiIsoTo.complex I

/-- The comparison map from the original complex to its injective model. -/
abbrev ι {K : CochainComplex 𝒜 ℤ} (I : InjectiveResolution K) :
    K ⟶ I.complex :=
  Plus.TermsIn.QuasiIsoTo.comparison I

/-- The morphism of bounded-below injective models underlying a resolution morphism. -/
abbrev modelHom {K : CochainComplex 𝒜 ℤ} {I J : InjectiveResolution K} (f : I ⟶ J) :
    I.model ⟶ J.model :=
  Plus.TermsIn.QuasiIsoTo.modelHom f

/-- The cochain map underlying a morphism of injective resolutions. -/
abbrev hom {K : CochainComplex 𝒜 ℤ} {I J : InjectiveResolution K} (f : I ⟶ J) :
    I.complex ⟶ J.complex :=
  Plus.TermsIn.QuasiIsoTo.hom f

end InjectiveResolution

namespace Plus.TermsIn.Bounded.QuasiIso

variable {a : ℤ} {K I : CochainComplex 𝒜 ℤ} {α : K ⟶ I}

/-- Package a bounded-below quasi-isomorphism into a termwise-injective complex
as a cochain-complex injective resolution. -/
@[stacks 013I]
abbrev toInjectiveResolution
    (h : Plus.TermsIn.Bounded.QuasiIso (isInjective 𝒜) a K I α) :
    InjectiveResolution K :=
  InjectiveResolution.mk h.toPlus α h.quasiIso

end Plus.TermsIn.Bounded.QuasiIso

namespace Plus.TermsIn.Bounded.QuasiIso.Mono

variable {a : ℤ} {K I : CochainComplex 𝒜 ℤ} {α : K ⟶ I}

/-- Package a termwise-monomorphic bounded-below quasi-isomorphism into a
termwise-injective complex as a cochain-complex injective resolution. -/
@[stacks 013I]
abbrev toInjectiveResolution
    (h : Plus.TermsIn.Bounded.QuasiIso.Mono (isInjective 𝒜) a K I α) :
    InjectiveResolution K :=
  h.toQuasiIso.toInjectiveResolution

end Plus.TermsIn.Bounded.QuasiIso.Mono

namespace InjectiveResolution

end InjectiveResolution

end CochainComplex

