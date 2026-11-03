/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Impurity.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Impurity.Henselization

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Remark 38.16.2 (1): for a locally finite type morphism and a finite type quasicoherent
module, the absence of elementary impurities above `s` is equivalent to the absence of
impurities whose base-change morphism is quasi-finite at the special point. -/

/- Remark 38.16.2 (2): over a chosen henselization of `S` at `s`, absence of impurities
is equivalent to every relative associated point specializing to the closed fibre. -/

