/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Right.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Maps of Variable-Lower-Bound Right Resolutions

This leaf gives cochain-complex names to the generic maps between bounded-below termwise right
resolutions over different source complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex.Plus.TermsIn.QuasiIsoTo

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A] [CategoryWithHomology A]
  {P : ObjectProperty A}

/-- A map of variable-lower-bound termwise right resolutions over a cochain map. -/
@[stacks 05T6 "map of variable-lower-bound resolutions"]
abbrev Map {K L : CochainComplex A ℤ} (f : K ⟶ L)
    (R : QuasiIsoTo P K) (S : QuasiIsoTo P L) :=
  LocalizerMorphism.RightResolution.Map f R S

namespace Map

variable {K L M : CochainComplex A ℤ} {f : K ⟶ L} {g : L ⟶ M}
  {R : QuasiIsoTo P K} {S : QuasiIsoTo P L} {T : QuasiIsoTo P M}

variable {N : CochainComplex A ℤ} {h : M ⟶ N} {U : QuasiIsoTo P N}

/-- The bundled termwise model morphism underlying a map of right resolutions. -/
abbrev modelHom (m : Map f R S) : R.model ⟶ S.model :=
  LocalizerMorphism.RightResolution.Map.modelHom m

/-- The cochain map between the resolving complexes. -/
abbrev hom (m : Map f R S) : R.complex ⟶ S.complex :=
  LocalizerMorphism.RightResolution.Map.hom m

/-- Construct a map of variable-lower-bound right resolutions from its model morphism and
comparison square. -/
def mk (modelHom : R.model ⟶ S.model)
    (naturality : R.comparison ≫ (Plus.TermsIn.ι P).map modelHom = f ≫ S.comparison) :
    Map f R S where
  modelHom := modelHom
  comparison_naturality := naturality

/-- The identity map of a variable-lower-bound right resolution. -/
abbrev id (R : QuasiIsoTo P K) : Map (𝟙 K) R R :=
  LocalizerMorphism.RightResolution.Map.id R

/-- Compose maps of variable-lower-bound right resolutions. -/
abbrev comp (m : Map f R S) (n : Map g S T) : Map (f ≫ g) R T :=
  LocalizerMorphism.RightResolution.Map.comp m n

/-- Reindex a map of right resolutions along an equality of cochain maps. -/
abbrev reindex {f' : K ⟶ L} (e : f = f') (m : Map f R S) : Map f' R S :=
  LocalizerMorphism.RightResolution.Map.reindex e m

/-- Regard a morphism in one resolution fiber as a map over the identity cochain map. -/
abbrev ofHom {R S : QuasiIsoTo P K} (m : R ⟶ S) : Map (𝟙 K) R S :=
  LocalizerMorphism.RightResolution.Map.ofHom m

/-- Regard a resolution map over the identity as a morphism in one resolution fiber. -/
abbrev toHom {R S : QuasiIsoTo P K} (m : Map (𝟙 K) R S) : R ⟶ S :=
  LocalizerMorphism.RightResolution.Map.toHom m

/-- Morphisms in one resolution fiber are equivalent to maps over the identity cochain map. -/
abbrev homEquiv {R S : QuasiIsoTo P K} : (R ⟶ S) ≃ Map (𝟙 K) R S :=
  LocalizerMorphism.RightResolution.Map.homEquiv

end Map

end CochainComplex.Plus.TermsIn.QuasiIsoTo

