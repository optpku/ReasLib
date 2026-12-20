/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Left.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Maps of Variable-Upper-Bound Left Resolutions

This leaf gives cochain-complex names to the generic maps between bounded-above termwise left
resolutions over different source complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex.Minus.TermsIn.QuasiIsoFrom

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A] [CategoryWithHomology A]
  {P : ObjectProperty A}

/-- A map of variable-upper-bound termwise left resolutions over a cochain map. -/
@[stacks 05T7 "map of variable-upper-bound resolutions"]
abbrev Map {K L : CochainComplex A ℤ} (f : K ⟶ L)
    (R : QuasiIsoFrom P K) (S : QuasiIsoFrom P L) :=
  LocalizerMorphism.LeftResolution.Map f R S

namespace Map

variable {K L M : CochainComplex A ℤ} {f : K ⟶ L} {g : L ⟶ M}
  {R : QuasiIsoFrom P K} {S : QuasiIsoFrom P L} {T : QuasiIsoFrom P M}

variable {N : CochainComplex A ℤ} {h : M ⟶ N} {U : QuasiIsoFrom P N}

/-- The bundled termwise model morphism underlying a map of left resolutions. -/
abbrev modelHom (m : Map f R S) : R.model ⟶ S.model :=
  LocalizerMorphism.LeftResolution.Map.modelHom m

/-- The cochain map between the resolving complexes. -/
abbrev hom (m : Map f R S) : R.complex ⟶ S.complex :=
  LocalizerMorphism.LeftResolution.Map.hom m

/-- Construct a map of variable-upper-bound left resolutions from its model morphism and
comparison square. -/
def mk (modelHom : R.model ⟶ S.model)
    (naturality : (Minus.TermsIn.ι P).map modelHom ≫ S.comparison = R.comparison ≫ f) :
    Map f R S where
  modelHom := modelHom
  comparison_naturality := naturality

/-- The identity map of a variable-upper-bound left resolution. -/
abbrev id (R : QuasiIsoFrom P K) : Map (𝟙 K) R R :=
  LocalizerMorphism.LeftResolution.Map.id R

/-- Compose maps of variable-upper-bound left resolutions. -/
abbrev comp (m : Map f R S) (n : Map g S T) : Map (f ≫ g) R T :=
  LocalizerMorphism.LeftResolution.Map.comp m n

/-- Reindex a map of left resolutions along an equality of cochain maps. -/
abbrev reindex {f' : K ⟶ L} (e : f = f') (m : Map f R S) : Map f' R S :=
  LocalizerMorphism.LeftResolution.Map.reindex e m

/-- Regard a morphism in one resolution fiber as a map over the identity cochain map. -/
abbrev ofHom {R S : QuasiIsoFrom P K} (m : R ⟶ S) : Map (𝟙 K) R S :=
  LocalizerMorphism.LeftResolution.Map.ofHom m

/-- Regard a resolution map over the identity as a morphism in one resolution fiber. -/
abbrev toHom {R S : QuasiIsoFrom P K} (m : Map (𝟙 K) R S) : R ⟶ S :=
  LocalizerMorphism.LeftResolution.Map.toHom m

/-- Morphisms in one resolution fiber are equivalent to maps over the identity cochain map. -/
abbrev homEquiv {R S : QuasiIsoFrom P K} : (R ⟶ S) ≃ Map (𝟙 K) R S :=
  LocalizerMorphism.LeftResolution.Map.homEquiv

end Map

end CochainComplex.Minus.TermsIn.QuasiIsoFrom

