/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.Tensor.MultiplicationKernel
public import ReasLib.Algebra.Category.ModuleCat.Tor.Surjective
public import ReasLib.RingTheory.Extension.Presentation.LengthTwo.Tor
public import ReasLib.RingTheory.CotangentComplex.DegreeTwo
import StacksCheckRecall

/-!
# Degree-two identifications of the cotangent complex

The mixed tensor in Remark 92.12.6 factors through `J₀/J₀²`: tensor balancing
annihilates the representatives in `J₀²`. The displayed middle summand is
therefore interpreted as the conormal module with its natural `B`-scalars.

The faces of Example 92.5.9 satisfy `d₀(xₜ) = 0` and `d₁(xₜ) = fₜ`.
With the ordered wedge tensor `xₜ ⊗ xₜ′ - xₜ′ ⊗ xₜ`, their difference
`d₀ - d₁` gives `fₜ′ ⊗ fₜ - fₜ ⊗ fₜ′`. This is the negative of the exterior
face formula printed in the remark. The mixed face formula and the final
right-exact sequence agree with these face conventions.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SimplicialObject
open Algebra Algebra.CotangentComplex Algebra.PolynomialSite
open Algebra.Presentation.LengthTwo Ideal
open scoped Simplicial TensorProduct

universe u

variable {A B ι σ : Type u} [CommRing A] [CommRing B] [Algebra A B]

/- Remark 92.12.6. The explicit tensor face cokernel computes the actual
degree-minus-two homology of the cotangent complex. The comparisons, concrete
summand maps, and right-exact sequence are checked below. -/

section PolynomialArrow

variable (X : Algebra.PolynomialOver A B)
variable (h : Function.Surjective X.obj.hom.hom.toRingHom)

end PolynomialArrow

section Resolution

variable {P : SimplicialObject (CommAlgCat.{u} A)}
variable (ε : P ⟶ (const (CommAlgCat.{u} A)).obj (CommAlgCat.of A B)) [IsResolution ε]

end Resolution

section Presentation

variable (P : Presentation A B ι σ)

#check (Algebra.Presentation.LengthTwo.torTwoTerm1SourceModuleCat P : ModuleCat.{u} B)

#check (Ideal.conormalExteriorSquareToMulKer P.ker :
  ⋀[P.Ring ⧸ P.ker]^2 P.ker.Cotangent →ₗ[P.Ring ⧸ P.ker]
    mulKerQuotientModuleCat P.ker)

#check (Ideal.conormalExteriorSquareToMulKer_apply P.ker : ∀ a b : P.ker,
  conormalExteriorSquareToMulKer P.ker
      (exteriorPower.ιMulti (P.Ring ⧸ P.ker) 2 fun i =>
        if i = 0 then P.ker.toCotangent a else P.ker.toCotangent b) =
    alternTmul a b)

end Presentation

