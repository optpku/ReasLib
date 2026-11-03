/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Pushforward.Abelian
public import ReasLib.AlgebraicGeometry.Crystalline.Base
public import ReasLib.AlgebraicGeometry.Crystalline.Module.Underlined.Conditions
public import ReasLib.AlgebraicGeometry.Crystalline.Module.Tensor.Conditions
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Crystalline CrystallineModuleSheaf

universe u

namespace AlgebraicGeometry.Scheme.Crystalline.DerivedPushforward

variable {p : ℕ} [Fact (Nat.Prime p)]
variable (B : Base.{u} p)

end AlgebraicGeometry.Scheme.Crystalline.DerivedPushforward
