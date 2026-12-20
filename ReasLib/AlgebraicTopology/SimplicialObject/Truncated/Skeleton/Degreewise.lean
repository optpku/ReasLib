/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.KanExtension.FiniteConnected
public import ReasLib.CategoryTheory.Functor.LeftKanExtension.ColimitMap
public import ReasLib.CategoryTheory.Functor.KanExtension.AtImage
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 018L

# Degreewise coordinates for simplicial skeleta

This file specializes the canonical pointwise left-Kan-extension coordinates to the chosen
objectwise skeleton of a truncated simplicial object. The definitions are abbreviations of the
generic owners; the namespace hides the repeated truncated-simplex inclusion and
costructured-arrow diagram from downstream statements.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped SimplexCategory.Truncated Simplicial

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject.Truncated.skeleton.degree

variable {C : Type u} [Category.{v} C]

/-- The costructured-arrow category indexing the value of an `m`-skeleton at `Delta`. -/
@[stacks 018L "degreewise skeleton index"]
abbrev Index (m : ℕ) (Delta : SimplexCategory) :=
  CostructuredArrow (SimplexCategory.Truncated.inclusion m).op (op Delta)

namespace Index

/-- A simplex morphism reindexes the costructured arrows used in the skeleton colimit. -/
@[stacks 018L "degreewise skeleton index reindexing"]
abbrev map {m : ℕ} {Delta Delta' : SimplexCategory} (f : Delta ⟶ Delta') :
    Index m Delta' ⥤ Index m Delta :=
  CostructuredArrow.map f.op

end Index

/-- The pointwise colimit diagram computing the value of `U.skeleton` at `Delta`. -/
@[stacks 018L "degreewise skeleton diagram"]
abbrev diagram {m : ℕ} (U : SimplicialObject.Truncated C m)
    (Delta : SimplexCategory) : Index m Delta ⥤ C :=
  CostructuredArrow.proj (SimplexCategory.Truncated.inclusion m).op (op Delta) ⋙ U

namespace inRange

/-- The costructured-arrow category at a degree equipped with a proof that it lies in the
truncation range. Keeping the proof in the index exposes the canonical colimit instance. -/
@[stacks 018M "in-range degreewise skeleton index"]
abbrev Index (m n : ℕ) (hn : n ≤ m) :=
  CostructuredArrow
    (SimplexCategory.Truncated.inclusion m).op
    ((SimplexCategory.Truncated.inclusion m).op.obj (op ⦋n, hn⦌ₘ))

/-- The skeleton colimit diagram at a degree equipped with its truncation-range proof. -/
@[stacks 018M "in-range degreewise skeleton diagram"]
abbrev diagram {m n : ℕ} (U : SimplicialObject.Truncated C m) (hn : n ≤ m) :
    Index m n hn ⥤ C :=
  CostructuredArrow.proj
      (SimplexCategory.Truncated.inclusion m).op
      ((SimplexCategory.Truncated.inclusion m).op.obj (op ⦋n, hn⦌ₘ)) ⋙ U

/-- In a degree within the truncation range, the original truncated degree is canonically
isomorphic to the colimit computing the skeleton. -/
@[stacks 018M "degreewise skeleton colimit within the truncation range"]
noncomputable abbrev iso {m n : ℕ} (U : SimplicialObject.Truncated C m) (hn : n ≤ m) :
    U.obj (op ⦋n, hn⦌ₘ) ≅ colimit (inRange.diagram U hn) :=
  Functor.LeftKanExtension.AtImage.iso
    (SimplexCategory.Truncated.inclusion m).op U (op ⦋n, hn⦌ₘ)

end inRange

/-- The canonical coordinate identifying a skeleton value with its pointwise colimit. -/
@[stacks 018L "degreewise skeleton colimit coordinate"]
noncomputable abbrev isoColimit {m : ℕ}
    (U : SimplicialObject.Truncated C m) [U.HasPointwiseSkeleton]
    (Delta : SimplexCategory) :
    U.skeleton.obj (op Delta) ≅ colimit (diagram U Delta) :=
  (SimplexCategory.Truncated.inclusion m).op.leftKanExtensionObjIsoColimit U (op Delta)

namespace inRange

end inRange

/-- The map between degreewise skeleton colimits induced by a simplex morphism. This is the
endpoint-minimal `LeftKanExtension.colimitMap` specialization. -/
@[stacks 018L "map between degreewise skeleton colimits"]
noncomputable abbrev colimitMap {m : ℕ} (U : SimplicialObject.Truncated C m)
    {Delta Delta' : SimplexCategory} (f : Delta ⟶ Delta')
    [HasColimit (diagram U Delta')]
    [HasColimit (diagram U Delta)] :
    colimit (diagram U Delta') ⟶ colimit (diagram U Delta) :=
  Functor.LeftKanExtension.colimitMap
    (SimplexCategory.Truncated.inclusion m).op U f.op

namespace isoColimit

end isoColimit

end CategoryTheory.SimplicialObject.Truncated.skeleton.degree
