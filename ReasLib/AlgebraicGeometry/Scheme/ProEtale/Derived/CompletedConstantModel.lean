/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.DerivedCompletion

/-!
# Termwise completed-constant models in `D(J, Λ)`

A derived sheaf of `Λ`-modules has a termwise completed-constant model when it
is isomorphic to a bounded cochain complex whose terms are completed constant
sheaves of finite projective `Λ^∧`-modules, with arbitrary sheaf differentials.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.ProEt

namespace Derived

variable {Λ : Type w} [CommRing Λ]
variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C) (I : Ideal Λ)
variable [HasWeakSheafify J (ModuleCat.{w} Λ)]
variable [∀ U : C, HasWeakSheafify (J.over U) (ModuleCat.{w} Λ)]
variable [Abelian (Sheaf J (ModuleCat.{w} Λ))]
variable [∀ U : C, Abelian (Sheaf (J.over U) (ModuleCat.{w} Λ))]
variable [HasDerivedCategory (Sheaf J (ModuleCat.{w} Λ))]

-- Local declaration justification (instance diamond): `Sheaf` is a `FullSubcategory`,
-- so `HasZeroMorphisms`/`Preadditive` are synthesized from that embedding, while
-- `DerivedCategory.Q` is typed using `Abelian.toPreadditive`.
attribute [-instance] ObjectProperty.instHasZeroMorphismsFullSubcategory
attribute [-instance] Preadditive.fullSubcategory

/-- A derived sheaf of `Λ`-modules has a termwise completed-constant model relative
to `I` when it is isomorphic in the derived category to a bounded cochain complex
whose terms are completed constant sheaves of finite projective `Λ^∧`-modules.
Differentials are arbitrary sheaf maps, not necessarily induced by module maps. -/
def HasTermwiseCompletedConstantModel
    (K : DerivedCategory (Sheaf J (ModuleCat.{w} Λ))) : Prop :=
  ∃ P : CochainComplex.Bounded (Sheaf J (ModuleCat.{w} Λ)),
    ∃ _ : DerivedCategory.Q.obj P.obj ≅ K,
      ∀ n : ℤ,
        ∃ M : ModuleCat.{w} (AdicCompletion I Λ),
          Module.Finite (AdicCompletion I Λ) M ∧
            Module.Projective (AdicCompletion I Λ) M ∧
              Nonempty (P.obj.X n ≅ constantAdicCompletionSheaf J I M)

end Derived

end AlgebraicGeometry.Scheme.ProEt

end
