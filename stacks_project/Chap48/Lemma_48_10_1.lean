/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.BaseChange.InternalHom.ClosedImmersion
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory RingedSite.Hom RingedSpace.ModuleDerived

noncomputable section

universe u

/- Lemma 48.10.1: in a Tor-independent cartesian square with `i : Z ⟶ X` a closed
immersion, the right-adjoint base-change component is invertible exactly when the canonical
pullback/internal-Hom comparison from `L(f)^* Rℋom(𝒪_Z, K)` is invertible. -/

