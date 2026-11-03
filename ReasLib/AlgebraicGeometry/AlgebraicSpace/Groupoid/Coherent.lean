/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.Category

/-!
# Coherent modules on groupoids in algebraic spaces

An equivariant quasi-coherent module on a groupoid `(U, R, s, t, c)` in algebraic
spaces is coherent precisely when the underlying `𝒪_U`-module is coherent. The
category of such objects is the full subcategory `Coh`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

variable {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}

namespace Coh

end Coh

end AlgebraicGeometry.GroupoidAlgebraicSpace
