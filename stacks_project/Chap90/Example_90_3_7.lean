/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.MvRatFunc.Frobenius
public import ReasLib.RingTheory.DualNumber.Derivation
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Pullback
import StacksCheckRecall

/-!
# An inseparable fibre product that is not an object of `C_Λ`

For the embedding `Λ = F_p(t₁,…,tₙ) → k = F_p(x₁,…,xₙ)` sending `tᵢ` to `xᵢ ^ p`,
the first partial derivative defines a section into `k[ε]`. Its algebra pullback
against the constant section is the kernel of that derivative and does not
surject onto `k` through the first projection.
-/

public section

open CategoryTheory TrivSqZeroExt MvRatFunc.Frobenius
open scoped DualNumber

section FunctionField

variable (n p : ℕ) [Fact p.Prime]

#check (MvRatFunc.Frobenius.functionField n p : Type)
#check (MvRatFunc.Frobenius.expandFraction n p : functionField n p →+* functionField n p)
#check (MvRatFunc.Frobenius.baseSubfield n p : Subfield (functionField n p))
#check (MvRatFunc.Frobenius.baseField n p : Type)

variable (index : Fin n)

variable (other : Fin n) (h_ne : other ≠ index)

end FunctionField

section Derivation

variable {Λ k : Type} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k] (D : Derivation Λ k k)

#check (ArtinianLocalAlgCat.residue Λ k : ArtinianLocalAlgCat Λ k)
#check (ArtinianLocalAlgCat.dualNumber Λ k : ArtinianLocalAlgCat Λ k)

variable (left right : k)

end Derivation

/- Example 90.3.7: The algebra pullback of the first partial-derivative section and
the constant inclusion into dual numbers does not surject onto the residue field,
so its natural residue map does not make it an object of `C_Λ`. -/

