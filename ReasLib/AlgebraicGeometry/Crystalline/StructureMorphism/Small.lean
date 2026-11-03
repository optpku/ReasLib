/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.ClosedComparison
public import ReasLib.AlgebraicGeometry.Crystalline.ZariskiComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.SmallToBig

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Crystalline.Base

variable {p : ℕ} [Fact p.Prime] (B : Base.{u} p)

variable [HasSheafify B.source.smallZariskiTopology (Type (u + 1))]
variable [HasSheafify B.ideal.subscheme.smallZariskiTopology (Type (u + 1))]

variable (h_p₀ : ∀ U : B.ideal.subscheme.affineOpens, IsNilpotent (p : Γ(B.ideal.subscheme, U)))

end AlgebraicGeometry.Scheme.Crystalline.Base
