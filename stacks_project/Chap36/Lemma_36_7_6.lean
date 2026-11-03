/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison.AffineDiagonal

@[expose] public section

open CategoryTheory Limits

universe u

/- Lemma 36.7.6: for a morphism between quasi-compact schemes with affine diagonal,
right-derived quasicoherent pushforward commutes, up to natural isomorphism, with the
canonical comparisons to derived modules having quasicoherent cohomology. -/

