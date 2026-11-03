/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Devissage
import StacksCheckRecall

open AlgebraicGeometry

universe u

/- Lemma 30.12.8: let `X` be a nonempty Noetherian scheme and let `P` be an
extension-closed property of coherent `𝒪_X`-modules which descends from nonempty finite
self-coproducts. If `P` admits a generic model on every irreducible closed support, then `P`
holds for every coherent module on `X`. -/

