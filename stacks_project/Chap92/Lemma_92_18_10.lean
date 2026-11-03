/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.NaiveComparison
import StacksCheckRecall

/-!
# Comparison of the sheaf cotangent complex with the naive cotangent complex

Lemma 92.18.10 records the canonical cochain map `L(φ) ⟶ NL(B/A)` identifying the naive
cotangent complex with the good truncation `τ_{≥ -1} L(φ)`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open HomologicalComplex
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.CotangentComplex
open scoped SheafOfModules.RingedSite.CotangentComplex

noncomputable section

universe u

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{u})]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{u}]

variable {A B : Sheaf J CommRingCat.{u}} (φ : A ⟶ B)

/- Lemma 92.18.10. For a homomorphism `φ : A ⟶ B` of commutative ring sheaves on a site,
the canonical map `L(φ) ⟶ NL_{B/A}` identifies the naive cotangent complex with the good
truncation `τ_{≥ -1} L(φ)`. Its degree-zero component is the canonical presentation
identification; its degree-minus-one component sends `d f ⊗ b` to the class of
`(d₀ f - d₁ f) b` in `I/I²`, and its other components vanish. -/

end
end
