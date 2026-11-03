/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.Derived.BaseChange

/-! Completed derived base change on small pro-étale sites. -/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.ProEt AlgebraicGeometry.Scheme.ProetaleDerived RingedSite

universe u v

