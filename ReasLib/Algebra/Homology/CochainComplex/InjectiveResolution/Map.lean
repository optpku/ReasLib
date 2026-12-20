/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Definition
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable.Map

/-!
# Maps of Injective Resolutions

This file specializes the neutral cross-object right-resolution map to bounded-below injective
models.  It packages the comparison square used by downstream derived and spectral-sequence
constructions.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.InjectiveResolution

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/-- A map of injective resolutions lying over a cochain map. -/
@[stacks 013I "map of injective resolutions"]
abbrev Map {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L)
    (I : InjectiveResolution K) (J : InjectiveResolution L) :=
  Plus.TermsIn.QuasiIsoTo.Map f I J

namespace Map

variable {K L M : CochainComplex 𝒜 ℤ} {f : K ⟶ L} {g : L ⟶ M}
  {I : InjectiveResolution K} {J : InjectiveResolution L}
  {H : InjectiveResolution M}

variable {N : CochainComplex 𝒜 ℤ} {h : M ⟶ N} {T : InjectiveResolution N}

/-- The morphism between bounded-below injective models. -/
abbrev modelHom (m : Map f I J) : I.model ⟶ J.model :=
  Plus.TermsIn.QuasiIsoTo.Map.modelHom m

/-- The cochain map between the resolving complexes. -/
abbrev hom (m : Map f I J) : I.complex ⟶ J.complex :=
  Plus.TermsIn.QuasiIsoTo.Map.hom m

/-- Construct a map of injective resolutions from its morphism of injective models and
comparison square. -/
def mk (modelHom : I.model ⟶ J.model)
    (naturality : I.ι ≫ (InjectivePlus.ι 𝒜).map modelHom = f ≫ J.ι) : Map f I J :=
  Plus.TermsIn.QuasiIsoTo.Map.mk modelHom naturality

/-- The identity map of an injective resolution. -/
abbrev id (I : InjectiveResolution K) : Map (𝟙 K) I I :=
  Plus.TermsIn.QuasiIsoTo.Map.id I

/-- Compose maps of injective resolutions. -/
abbrev comp (m : Map f I J) (n : Map g J H) : Map (f ≫ g) I H :=
  Plus.TermsIn.QuasiIsoTo.Map.comp m n

/-- Reindex a map of injective resolutions along an equality of cochain maps. -/
abbrev reindex {f' : K ⟶ L} (e : f = f') (m : Map f I J) : Map f' I J :=
  Plus.TermsIn.QuasiIsoTo.Map.reindex e m

/-- Regard a morphism in one injective-resolution fiber as a map over the identity. -/
abbrev ofHom {I J : InjectiveResolution K} (m : I ⟶ J) : Map (𝟙 K) I J :=
  Plus.TermsIn.QuasiIsoTo.Map.ofHom m

/-- Regard an injective-resolution map over the identity as a morphism in one fiber. -/
abbrev toHom {I J : InjectiveResolution K} (m : Map (𝟙 K) I J) : I ⟶ J :=
  Plus.TermsIn.QuasiIsoTo.Map.toHom m

/-- Morphisms in one injective-resolution fiber are equivalent to maps over the identity. -/
abbrev homEquiv {I J : InjectiveResolution K} : (I ⟶ J) ≃ Map (𝟙 K) I J :=
  Plus.TermsIn.QuasiIsoTo.Map.homEquiv

end Map

end CochainComplex.InjectiveResolution

