/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Crystalline.StructureMorphism.Small

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Crystalline

variable {p : ℕ} [Fact p.Prime] (B : Base.{u} p)

variable [HasSheafify B.source.smallZariskiTopology (Type (u + 1))]
variable [HasSheafify B.ideal.subscheme.smallZariskiTopology (Type (u + 1))]

/- Remark 60.9.6 (Structure morphism).
The lower route through the source and the canonical closed subscheme defines
the crystalline structure morphism without local nilpotence on that subscheme. -/

variable (h_p₀ : ∀ U : B.ideal.subscheme.affineOpens, IsNilpotent (p : Γ(B.ideal.subscheme, U)))

end AlgebraicGeometry.Scheme.Crystalline

