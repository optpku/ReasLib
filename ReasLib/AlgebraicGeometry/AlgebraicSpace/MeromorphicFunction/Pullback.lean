/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Square
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.MeromorphicFunction

/-!
# Pullbacks of meromorphic functions on algebraic spaces

A morphism of algebraic spaces pulls regular structure sections back to regular structure
sections when this holds on every commutative étale square. This is the algebraic-space
analogue of the locally ringed condition that pullbacks of meromorphic functions are defined.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace
