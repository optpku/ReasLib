/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Pushforward.Vanishing
public import ReasLib.AlgebraicGeometry.Crystalline.Connection
public import ReasLib.AlgebraicGeometry.Crystalline.DeRham.Pushforward
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Crystalline CrystallineModuleSheaf

universe u

variable {p : ℕ} [Fact (Nat.Prime p)]
variable (B : Base.{u} p)

variable

    [HasSheafify B.source.smallZariskiTopology AddCommGrpCat.{u}]
    [Abelian (Sheaf B.source.smallZariskiTopology AddCommGrpCat.{u})]
    
    [HasDerivedCategory (Sheaf B.source.smallZariskiTopology AddCommGrpCat.{u})]
    

/- Remark 60.23.2 (1): Locally quasi-coherent crystalline module sheaves with
epimorphic closed-immersion comparisons have positive-form tensor vanishing;
no crystal condition is required. -/

/- Remark 60.23.2 (2): This vanishing applies to every differential power,
including degree zero, without a crystal condition. -/

/- Remark 60.23.2 (3): This vanishing applies to the underlined module of
any quasi-coherent source module. -/

/- Remark 60.23.2 (4): In particular it applies to the underlined structure
module, the additive structure sheaf. -/

/- Remark 60.23.2 (5): The canonical de Rham construction uses the integrable
connection supplied for crystals. This does not exclude other constructions
for particular non-crystals. -/

/- Remark 60.23.2 (6): The current full de Rham truncation theorem applies to
crystals in quasi-coherent modules. -/

