/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Over
public import ReasLib.CategoryTheory.Sites.Simplicial.Homology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Augmented simplicial presheaves

This leaf owns the degree-zero, degree-one, and higher matching maps associated to an
augmentation, together with the induced degree-zero homology comparison.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open AlgebraicTopology
open Limits
open Opposite
open _root_.CategoryTheory.SimplicialObject
open scoped Simplicial

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasSheafify J AddCommGrpCat.{max w v}]
variable {K : SimplicialObject (Cᵒᵖ ⥤ Type (max w v))}
variable {𝒢 : Cᵒᵖ ⥤ Type (max w v)}

namespace SimplicialPresheaf.Homology

/-- The degree-zero homology map induced by an augmentation of a simplicial presheaf. -/
@[stacks 01GC "augmentation map"]
noncomputable abbrev augmentationMap
    (A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type (max w v))) :
    (functor J 0).obj A.left ⟶ J.freeAbelianSheaf A.right :=
  (functor J 0).map A.hom ≫ (constZeroIsoApp J A.right).hom

end SimplicialPresheaf.Homology

namespace SimplicialPresheaf.Homology.CechNerve

end SimplicialPresheaf.Homology.CechNerve

namespace SimplicialPresheaf.Homology.Comparison

end SimplicialPresheaf.Homology.Comparison

end CategoryTheory
