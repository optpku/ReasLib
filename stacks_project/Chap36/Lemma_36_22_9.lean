/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.BaseChange
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory
open RingedSite.Hom.DerivedAdjunction

universe u

/- Lemma 36.22.9: for a Tor-independent cartesian square whose map `i : Z ⟶ X` is a
closed immersion, the canonical unbounded derived base-change transformation is invertible. -/

