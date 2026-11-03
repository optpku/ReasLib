/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Locus.WeaklyAssociated
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/- Theorem 38.13.6 (1): if `f : X ⟶ S` is locally of finite presentation, `F` is a
quasicoherent finite-type module on `X`, and `S.weakAss` is locally finite, then the locus where
`F` is flat over `S` is open. -/

/- Theorem 38.13.6 (2): on the relative-flatness locus, the restriction of `F` is finitely
presented. -/

/- Theorem 38.13.6 (3): on the relative-flatness locus, the restriction of `F` is flat over
`S`. -/

end AlgebraicGeometry.Scheme.Modules
