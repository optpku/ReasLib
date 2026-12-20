/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Basic
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable.Map

/-!
# Maps of Projective Resolutions

This file specializes the neutral cross-object left-resolution map to bounded-above projective
models.  It packages the comparison square used by downstream derived and Ext constructions.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.ProjectiveResolution

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/-- A map of projective resolutions lying over a cochain map. -/
@[stacks 0643 "map of projective resolutions"]
abbrev Map {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L)
    (P : ProjectiveResolution K) (Q : ProjectiveResolution L) :=
  Minus.TermsIn.QuasiIsoFrom.Map f P Q

namespace Map

variable {K L M : CochainComplex 𝒜 ℤ} {f : K ⟶ L} {g : L ⟶ M}
  {P : ProjectiveResolution K} {Q : ProjectiveResolution L}
  {R : ProjectiveResolution M}

variable {N : CochainComplex 𝒜 ℤ} {h : M ⟶ N} {T : ProjectiveResolution N}

/-- The morphism between bounded-above projective models. -/
abbrev modelHom (m : Map f P Q) : P.model ⟶ Q.model :=
  Minus.TermsIn.QuasiIsoFrom.Map.modelHom m

/-- The cochain map between the resolving complexes. -/
abbrev hom (m : Map f P Q) : P.complex ⟶ Q.complex :=
  Minus.TermsIn.QuasiIsoFrom.Map.hom m

/-- Construct a map of projective resolutions from its morphism of projective models and
comparison square. -/
def mk (modelHom : P.model ⟶ Q.model)
    (naturality : (ProjectiveMinus.ι 𝒜).map modelHom ≫ Q.π = P.π ≫ f) : Map f P Q :=
  Minus.TermsIn.QuasiIsoFrom.Map.mk modelHom naturality

/-- The identity map of a projective resolution. -/
abbrev id (P : ProjectiveResolution K) : Map (𝟙 K) P P :=
  Minus.TermsIn.QuasiIsoFrom.Map.id P

/-- Compose maps of projective resolutions. -/
abbrev comp (m : Map f P Q) (n : Map g Q R) : Map (f ≫ g) P R :=
  Minus.TermsIn.QuasiIsoFrom.Map.comp m n

/-- Reindex a map of projective resolutions along an equality of cochain maps. -/
abbrev reindex {f' : K ⟶ L} (e : f = f') (m : Map f P Q) : Map f' P Q :=
  Minus.TermsIn.QuasiIsoFrom.Map.reindex e m

/-- Regard a morphism in one projective-resolution fiber as a map over the identity. -/
abbrev ofHom {P Q : ProjectiveResolution K} (m : P ⟶ Q) : Map (𝟙 K) P Q :=
  Minus.TermsIn.QuasiIsoFrom.Map.ofHom m

/-- Regard a projective-resolution map over the identity as a morphism in one fiber. -/
abbrev toHom {P Q : ProjectiveResolution K} (m : Map (𝟙 K) P Q) : P ⟶ Q :=
  Minus.TermsIn.QuasiIsoFrom.Map.toHom m

/-- Morphisms in one projective-resolution fiber are equivalent to maps over the identity. -/
abbrev homEquiv {P Q : ProjectiveResolution K} : (P ⟶ Q) ≃ Map (𝟙 K) P Q :=
  Minus.TermsIn.QuasiIsoFrom.Map.homEquiv

end Map

end CochainComplex.ProjectiveResolution
