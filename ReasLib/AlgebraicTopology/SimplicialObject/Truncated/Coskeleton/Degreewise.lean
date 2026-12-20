/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
public import ReasLib.CategoryTheory.Functor.RightKanExtension.LimitMap
public import ReasLib.CategoryTheory.Functor.KanExtension.AtImage
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0183

# Degreewise coordinates for simplicial coskeleta

This file specializes the canonical pointwise right-Kan-extension coordinates to the objectwise
coskeleton of a truncated simplicial object. The definitions are abbreviations of the generic
owners; the namespace only hides the repeated truncated-simplex inclusion and structured-arrow
diagram from downstream statements.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped SimplexCategory.Truncated Simplicial

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject.Truncated.coskeleton.degree

variable {C : Type u} [Category.{v} C]

/-- The structured-arrow category indexing the value of an `m`-coskeleton at `Delta`. -/
@[stacks 0183 "degreewise coskeleton index"]
abbrev Index (m : ℕ) (Delta : SimplexCategory) :=
  StructuredArrow (op Delta) (SimplexCategory.Truncated.inclusion m).op

namespace Index

/-- A simplex morphism reindexes the structured arrows used in the coskeleton limit. -/
@[stacks 0183 "degreewise coskeleton index reindexing"]
abbrev map {m : ℕ} {Delta Delta' : SimplexCategory} (f : Delta ⟶ Delta') :
    Index m Delta ⥤ Index m Delta' :=
  StructuredArrow.map f.op

end Index

/-- The pointwise limit diagram computing the value of `U.coskeleton` at `Delta`. -/
@[stacks 0183 "degreewise coskeleton diagram"]
abbrev diagram {m : ℕ} (U : SimplicialObject.Truncated C m)
    (Delta : SimplexCategory) : Index m Delta ⥤ C :=
  StructuredArrow.proj (op Delta) (SimplexCategory.Truncated.inclusion m).op ⋙ U

namespace inRange

/-- The structured-arrow category at a degree equipped with a proof that it lies in the
truncation range. Keeping the proof in the index exposes the canonical limit instance. -/
@[stacks 0184 "in-range degreewise coskeleton index"]
abbrev Index (m n : ℕ) (hn : n ≤ m) :=
  StructuredArrow
    ((SimplexCategory.Truncated.inclusion m).op.obj (op ⦋n, hn⦌ₘ))
    (SimplexCategory.Truncated.inclusion m).op

/-- The coskeleton limit diagram at a degree equipped with its truncation-range proof. -/
@[stacks 0184 "in-range degreewise coskeleton diagram"]
abbrev diagram {m n : ℕ} (U : SimplicialObject.Truncated C m) (hn : n ≤ m) :
    Index m n hn ⥤ C :=
  StructuredArrow.proj
      ((SimplexCategory.Truncated.inclusion m).op.obj (op ⦋n, hn⦌ₘ))
      (SimplexCategory.Truncated.inclusion m).op ⋙ U

/-- In a degree within the truncation range, the limit computing the coskeleton is canonically
isomorphic to the original truncated degree. -/
@[stacks 0184 "degreewise coskeleton limit within the truncation range"]
noncomputable abbrev iso {m n : ℕ} (U : SimplicialObject.Truncated C m) (hn : n ≤ m) :
    limit (inRange.diagram U hn) ≅ U.obj (op ⦋n, hn⦌ₘ) :=
  Functor.RightKanExtension.AtImage.iso
    (SimplexCategory.Truncated.inclusion m).op U (op ⦋n, hn⦌ₘ)

end inRange

/-- The canonical coordinate identifying an objectwise coskeleton value with its pointwise
limit. -/
@[stacks 0183 "degreewise coskeleton limit coordinate"]
noncomputable abbrev isoLimit {m : ℕ}
    (U : SimplicialObject.Truncated C m) [U.HasPointwiseCoskeleton]
    (Delta : SimplexCategory) :
    (U.coskeleton).obj (op Delta) ≅ limit (diagram U Delta) :=
  Functor.RightKanExtension.objIsoLimit
    (SimplexCategory.Truncated.inclusion m).op U (op Delta)

namespace inRange

end inRange

/-- The map between degreewise objectwise-coskeleton limits induced by a simplex morphism. This
is the endpoint-minimal `RightKanExtension.limitMap` specialization. -/
@[stacks 0183 "map between degreewise coskeleton limits"]
noncomputable abbrev limitMap {m : ℕ} (U : SimplicialObject.Truncated C m)
    {Delta Delta' : SimplexCategory} (f : Delta ⟶ Delta')
    [HasLimit (diagram U Delta')]
    [HasLimit (diagram U Delta)] :
    limit (diagram U Delta') ⟶ limit (diagram U Delta) :=
  Functor.RightKanExtension.limitMap
    (SimplexCategory.Truncated.inclusion m).op U f.op

namespace isoLimit

end isoLimit

end CategoryTheory.SimplicialObject.Truncated.coskeleton.degree
