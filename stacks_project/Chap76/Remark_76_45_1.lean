/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.SchemeComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.PseudoCoherent.Relative.Representable
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived


universe u

/- Remark 76.45.1 (1): Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
representable algebraic spaces over `S` which is locally of finite type, represented
by `f0 : X0 ⟶ Y0`. Then `f0` is locally of finite type. -/

/- Remark 76.45.1 (2): If `E` is an object of `D_QCoh(𝒪_X)` for `X = ofOver X0`,
then `E` is the pullback of a unique object `E0` in `D_QCoh(𝒪_{X0})`, see
Lemma 75.4.2. -/

/- Remark 76.45.1 (3): In this situation the phrase “`E` is `m`-pseudo-coherent
relative to `Y`” means that `E0` is `m`-pseudo-coherent relative to `Y0` as defined
in Section 37.59. -/

