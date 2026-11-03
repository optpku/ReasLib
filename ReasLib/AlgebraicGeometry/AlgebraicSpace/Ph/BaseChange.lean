/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.Adjunction.Derived.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Square
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion
public import ReasLib.CategoryTheory.Sites.Over.Derived
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SmallToBig.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FppfEtale.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Ph.Adjunction
public import ReasLib.CategoryTheory.Sites.Over.Topos
import Mathlib.Tactic.CrossRefAttribute

/-!
# Small-étale to big-ph pushforward comparisons of algebraic spaces

Canonical inverse-image squares and right mates identifying small étale direct
images with big ph direct images after `a = π ∘ ε`, at the level of sheaves of
sets and of `D⁺` of abelian sheaves.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig

open CategoryTheory CategoryTheory.Limits CategoryTheory.Adjunction
open CategoryTheory.GrothendieckTopology
open CategoryTheory.Functor (associator isoWhiskerLeft isoWhiskerRight)
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PhComparison

variable {S : Scheme.{u}}

variable {X Y : AlgebraicSpace S} (f : X ⟶ Y)

end AlgebraicGeometry.AlgebraicSpace.PhComparison

end

end
