/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Situation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Abelian coefficients for the fppf–étale cohomology comparison

The essential image of the small-to-big étale inverse image gives the coefficient
families for comparing fppf and étale cohomology along finite morphisms.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale.SmallToBig
open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.GrothendieckTopology
open CategoryTheory.MorphismProperty

noncomputable section

universe u i

namespace AlgebraicGeometry.Scheme.FppfEtale

section Coefficients

variable (X : Scheme.{u})

end Coefficients

end AlgebraicGeometry.Scheme.FppfEtale

end
