/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Cohomology.AlphaP
public import ReasLib.AlgebraicGeometry.Crystalline.Functoriality.Abelian
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Pretriangulated
open SheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Crystalline

variable {p : ℕ} [Fact p.Prime] (B : Base.{u} p)
variable (h_p_mem : ∀ V : B.scheme.affineOpens, (p : Γ(B.scheme, V)) ∈ B.ideal.ideal V)
variable {X' : Scheme.{u}} (f : X' ⟶ B.source) (x'₀ : X' ⟶ B.ideal.subscheme)
variable (h_over : f ≫ B.sourceToClosed = x'₀)
variable [Scheme.IsCharP B.source p] [Scheme.IsCharP X' p]
variable [IsIteratedAlphaPCover p f]

variable [HasDerivedCategory.{u + 1} (Sheaf B.source.smallZariskiTopology AddCommGrpCat.{u + 1})]
variable [HasDerivedCategory.{u + 1} (Sheaf X'.smallZariskiTopology AddCommGrpCat.{u + 1})]

/- Lemma 60.25.4. For an iterated `α_p`-cover of constant degree `q`, the
cohomology sheaves of every distinguished cone of the crystalline coefficient
comparison are annihilated by `q`. -/

end AlgebraicGeometry.Scheme.Crystalline
