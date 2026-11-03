/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologyBaseChange.InternalHomPushforward.Flat

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.ModuleDerived
open RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/- Lemma 36.26.5 (1): if `f` is quasi-compact and quasi-separated, `E` is perfect, and
`G` is bounded above with quasi-coherent terms flat over `S`, then the canonical comparison
from `Lg^* Rf_* RHom(E, Q(G))` to the corresponding base-changed internal Hom formed using
the ordinary termwise pullback of `G` is an isomorphism. -/

/- Lemma 36.26.5 (2): if `f` is quasi-compact and quasi-separated, `E` is
pseudo-coherent, and `G` is bounded with quasi-coherent terms flat over `S`, then the
canonical comparison from `Lg^* Rf_* RHom(E, Q(G))` to the corresponding base-changed
internal Hom formed using the ordinary termwise pullback of `G` is an isomorphism. -/

end AlgebraicGeometry.Scheme.DerivedQCoh

end
