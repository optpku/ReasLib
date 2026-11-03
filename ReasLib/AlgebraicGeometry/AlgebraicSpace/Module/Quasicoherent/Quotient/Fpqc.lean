/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Equality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.DescentData.Fpqc

/-!
# Compatible families of quasi-coherent quotients along an fpqc covering

Given an fpqc covering of an algebraic space and fpqc coverings of the pairwise
fibre products, a compatible family is a family of quasi-coherent quotients of
the pulled-back module that restrict to the same quotient on each overlap.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

noncomputable section

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace.QCoh

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

namespace CompatibleFamily

end CompatibleFamily

end AlgebraicGeometry.AlgebraicSpace.QCoh

