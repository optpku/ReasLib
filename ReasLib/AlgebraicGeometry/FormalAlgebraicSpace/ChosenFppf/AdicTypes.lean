/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import ReasLib.RingTheory.Topology.Adic.Complete
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Basic

/-!
# Adic* and locally adic* formal algebraic spaces

An affine formal algebraic space is adic* when it arises as the directed
colimit of `Spec (A ⧸ I ^ (n + 1))` for an adic ring `A` with a finitely
generated ideal of definition, with bonding maps the canonical power
quotients. A formal algebraic space is locally adic* when every étale
affine chart that is representable by algebraic spaces is adic*.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace IsAdicStar

end IsAdicStar

namespace IsLocallyAdicStar

end IsLocallyAdicStar

end AlgebraicGeometry
