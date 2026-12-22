/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.HomDiagram
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Composition
public import Mathlib.RingTheory.FinitePresentation
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Flat.Availability
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Pushout
public import ReasLib.Algebra.Homology.HomologicalComplex.Flat
public import ReasLib.Algebra.Homology.HomologicalComplex.KFlat
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.Algebra.Category.ModuleCat.TensorProduct
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.FiniteProjective
public import ReasLib.CategoryTheory.Iso.Explicit
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import ReasLib.CategoryTheory.Functor.FullyFaithful.Source
import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.FullyFaithful
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.Restriction
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Pushout.Comparison
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Filtered scalar-extension descent

@stack 0DHX

This leaf records the reusable relative-ring interface behind filtered base-change descent.  The
two ring diagrams, their colimit cocones, the relative maps, and the target compatibility are
explicit data.  The descent assertion is proposition-valued; no stage object or comparison map is
hidden behind an existential choice.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.ModuleCat.DerivedExtension

variable {I : Type v} [Category.{w} I]

/-- `0DHX`: a filtered system of relative algebras together with both colimit cocones. -/
@[stacks 0DHX "relative filtered scalar-extension diagram"]
structure RelativeDiagram where
  /-- The filtered diagram of base rings. -/
  base : I ⥤ CommRingCat.{u}
  /-- The filtered diagram of algebras over the base stages. -/
  algebra : I ⥤ CommRingCat.{u}
  /-- The relative ring map at every stage, packaged naturally. -/
  relative : base ⟶ algebra
  /-- The explicit algebra structures used by the relative-perfect predicates. -/
  relativeAlg : ∀ i, Algebra (base.obj i) (algebra.obj i)
  /-- The bundled relative maps agree with the supplied algebra maps. -/
  relative_hom : ∀ i,
    @algebraMap (base.obj i) (algebra.obj i) inferInstance inferInstance (relativeAlg i) =
      (relative.app i).hom
  /-- The colimit cocone for the base diagram. -/
  baseCocone : Cocone base
  /-- The colimit cocone for the algebra diagram. -/
  algebraCocone : Cocone algebra
  /-- The induced map from the base colimit to the algebra colimit. -/
  targetMap : baseCocone.pt ⟶ algebraCocone.pt
  /-- The target algebra structure used by `IsPerfectOver`. -/
  targetAlg : Algebra baseCocone.pt algebraCocone.pt
  /-- The target algebra map agrees with `targetMap`. -/
  target_hom :
    @algebraMap baseCocone.pt algebraCocone.pt inferInstance inferInstance targetAlg =
      targetMap.hom
  /-- Compatibility of every stage relative map with the target relative map. -/
  target_natural : ∀ i,
    baseCocone.ι.app i ≫ targetMap = relative.app i ≫ algebraCocone.ι.app i

/-- `0DHX`: a relative diagram rooted at the source algebra, with every stage and the target
exhibited as its scalar base change.  The arrows are concrete data; `IsPushout` records exactly
the equations `Aᵢ = A₀ ⊗[R₀] Rᵢ` and `A = A₀ ⊗[R₀] R`. -/
@[stacks 0DHX "rooted tensor-stage presentation"]
structure RelativeDiagram.Rooted (D : RelativeDiagram (I := I)) where
  /-- The source stage carrying `R₀ → A₀`. -/
  origin : I
  /-- The designated arrow from the source stage to every stage. -/
  toStage : ∀ i, origin ⟶ i
  /-- The designated arrow at the source stage is the identity. -/
  toStage_origin : toStage origin = 𝟙 origin
  /-- The designated arrows commute with every transition map. -/
  toStage_natural : ∀ ⦃i j⦄ (f : i ⟶ j), toStage i ≫ f = toStage j
  /-- Every stage relative algebra is the pushout of the source relative algebra. -/
  stage_isPushout : ∀ i,
    IsPushout (D.relative.app origin) (D.base.map (toStage i))
      (D.algebra.map (toStage i)) (D.relative.app i)
  /-- The target relative algebra is the pushout of the source relative algebra. -/
  target_isPushout :
    IsPushout (D.relative.app origin) (D.baseCocone.ι.app origin)
      (D.algebraCocone.ι.app origin) D.targetMap

namespace RelativeDiagram

variable (D : RelativeDiagram.{u, v, w} (I := I))

/-- The stage algebra at `i`. -/
@[stacks 0DHX "stage algebra in a filtered scalar-extension diagram"]
abbrev stage (i : I) : CommRingCat.{u} := D.algebra.obj i

/-- The target algebra of the relative system. -/
@[stacks 0DHX "target algebra in a filtered scalar-extension diagram"]
abbrev target : CommRingCat.{u} := D.algebraCocone.pt

/- Proof strategy: express relative perfectness as pseudo-coherence plus finite Tor dimension, descend
a finite-presentation model of `K` and its finitely many differentials to a common filtered stage,
and use `hbase`, `halgebra`, `hflat`, and `hfp` to identify its scalar extension with `K` while
preserving both properties. -/

namespace Rooted

variable {D : RelativeDiagram.{u, v, w} (I := I)} (S : D.Rooted)

/-- Universe-aligned derived category for modules over rings in the ring universe. -/
@[stacks 0DHX "universe-aligned derived module category"]
abbrev DMod (A : Type u) [CommRing A] :=
  DerivedCategory (ModuleCat.{u, u} A)

/-- The derived category of the source algebra `A₀`. -/
@[stacks 0DHX "source derived module category"]
abbrev source (S : D.Rooted) :=
  DMod (D.algebra.obj S.origin)

/- Proof strategy: apply `congrArg CommRingCat.Hom.hom` to `D.algebra.map_comp` and rewrite the
indexing equality with `S.toStage_natural f`. -/

/- Proof strategy: unfold `stageHomMap`, simplify functoriality at `𝟙 i`, and use the identity
coherence of `derivedExtensionOfScalarsCompIso` together with `S.toStage_origin` and
`S.toStage_natural`. -/

/- Proof strategy: unfold both stage maps, rewrite `transitionExtension.map_comp`, and use the
associativity coherence of `derivedExtensionOfScalarsCompIso` for the three source-to-stage ring
maps; finish by categorical associativity. -/

/- Proof strategy: rewrite with `S.stageHomMap_id K₀ L₀ i`; `TypeCat.ofHom` sends the identity
function to the categorical identity. -/

/- Proof strategy: apply `congrArg TypeCat.ofHom` to
`S.stageHomMap_comp K₀ L₀ f g`. -/

/- The unrooted theorem above is useful when stagewise flatness and finite presentation are
  already packaged by a caller.  The textbook setup only assumes these properties at the root;
  the pushout fields of `S` are the intended transport boundary. -/

/- Proof strategy: use each `S.stage_isPushout i` to transport root flatness and finite
presentation to the stage relative map, use `S.target_isPushout` for the target comparison, and
apply `RelativeDiagram.exists_stage_of_isPerfectOver D hbase halgebra` with those stagewise
hypotheses. -/

/- Proof strategy: take the underlying ring-hom equality in naturality of the colimit cocone
`D.algebraCocone.ι` at `S.toStage i`, then simplify the cocone composition. -/

/- Proof strategy: unfold `stageToTargetHom` and `stageHomMap`, use functoriality of `D.extend`,
and apply the compatibility between `stageExtensionCompIso` and `targetExtensionCompIso` induced
by `toTarget_hom_comp`; reassociate the resulting composites. -/

/- Proof strategy: introduce `i`, `j`, `f`, and `β`, then apply
`S.stageToTargetHom_natural K₀ L₀ f β`. -/

/- Proof strategy: unfold the map field of `stageHomFunctor` and reduce to
`S.homDiagram_natural K₀ L₀ f β`. -/

/- Proof strategy: model `K₀` by a bounded-above finite-presentation complex and `L₀` by a bounded
relative-flat complex, descend the finitely many maps and homotopies through the filtered rooted
system, and apply the generic `DerivedCategory.FilteredColimit.HomDiagram` colimit criterion to the
explicit `S.homDiagram K₀ L₀`. -/

/- Proof strategy: obtain `S.HomColimit K₀ L₀` from `homDiagram_isColimit_exists`, eliminate its
`Nonempty` witness propositionally, and apply the generic `HomDiagram.factor` theorem to `α`. -/

/- Proof strategy: obtain the same canonical Hom-colimit witness as in `hom_factor` and apply
`HomDiagram.eventually_eq` to `x`, `y`, and `hxy`. -/

namespace IsRelativePerfectCategoryColimit

/- Proof strategy: unfold `IsRelativePerfectCategoryColimit`; the right-hand side is its defining
conjunction. -/

end IsRelativePerfectCategoryColimit

/- Proof strategy: use `IsRelativePerfectCategoryColimit.spec`; prove object descent with
`S.exists_stage_of_isPerfectOver hbase halgebra hflat hfp`, and prove the Hom clause with
`S.homDiagram_isColimit_exists hbase halgebra hflat hfp`. -/

end Rooted

end RelativeDiagram

end CategoryTheory.ModuleCat.DerivedExtension
