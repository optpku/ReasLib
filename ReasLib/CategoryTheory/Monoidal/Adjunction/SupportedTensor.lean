/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Monoidal.Adjunction.ProjectionFormula
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products followed by a supported right adjoint

This file owns the two-adjunction construction used for tensor products with support.  The
left-hand adjunction supplies the projection formula, while the second adjunction supplies the
support functor.  Keeping the construction at this level avoids making geometric files choose a
model for restriction, tensor products, or supported sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe uC uD vC vD

namespace CategoryTheory.Adjunction

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
variable {D : Type uD} [Category.{vD} D] [MonoidalCategory D]
variable {L : D ⥤ C} {P : C ⥤ D} {H : D ⥤ C}

section ExplicitTensor

variable {C₀ : Type uC} [Category.{vC} C₀]
variable {D₀ : Type uD} [Category.{vD} D₀]
variable {L₀ : D₀ ⥤ C₀} {P₀ : C₀ ⥤ D₀} {H₀ : D₀ ⥤ C₀}

namespace SupportTensor

/-- Take the support-adjunction mate of one ambient map for explicitly chosen binary functors.

This pointwise owner is the basic reusable API.  A family of ambient maps is not needed until a
natural transformation is being assembled, so downstream constructions can supply only the map at
the objects they are currently using. -/
@[stacks 0G75 "pointwise tensor support mate from explicit tensor functors"]
noncomputable def of
    (supportAdj : P₀ ⊣ H₀)
    (tensorC : C₀ ⥤ C₀ ⥤ C₀)
    (tensorD : D₀ ⥤ D₀ ⥤ D₀)
    (K M : D₀)
    (ambient :
      P₀.obj ((tensorC.obj (L₀.obj K)).obj (H₀.obj M)) ⟶
        (tensorD.obj K).obj M) :
    (tensorC.obj (L₀.obj K)).obj (H₀.obj M) ⟶
      H₀.obj ((tensorD.obj K).obj M) :=
  supportAdj.homEquiv _ _ ambient

end SupportTensor

/-- Take the support-adjunction mate of an ambient map for explicitly chosen binary functors.

This variant does not require monoidal instances on either category.  It is the reusable owner for
derived tensor models represented by a bifunctor (for example a closed-subset derived category);
`SupportTensor.of` is the pointwise core, while this family form is a convenience bridge. -/
@[stacks 0G75 "tensor product with support from explicit tensor functors"]
noncomputable def supportTensorOfFunctors
    (supportAdj : P₀ ⊣ H₀)
    (tensorC : C₀ ⥤ C₀ ⥤ C₀)
    (tensorD : D₀ ⥤ D₀ ⥤ D₀)
    (ambient : ∀ K M : D₀,
      P₀.obj ((tensorC.obj (L₀.obj K)).obj (H₀.obj M)) ⟶
        (tensorD.obj K).obj M)
    (K M : D₀) :
    (tensorC.obj (L₀.obj K)).obj (H₀.obj M) ⟶
      H₀.obj ((tensorD.obj K).obj M) :=
  SupportTensor.of supportAdj tensorC tensorD K M (ambient K M)

namespace supportTensorOfFunctors

end supportTensorOfFunctors

end ExplicitTensor

namespace SupportTensor

/-- Take the support-adjunction mate of one ambient tensor map in monoidal categories.

This is the monoidal specialization of `SupportTensor.of`; the ambient morphism is pointwise data,
so no full two-variable family is forced on callers. -/
@[stacks 0G75 "pointwise tensor support mate"]
noncomputable def ofMonoidal
    (supportAdj : P ⊣ H)
    (K M : D)
    (ambient : P.obj ((L.obj K) ⊗ (H.obj M)) ⟶ K ⊗ M) :
    (L.obj K) ⊗ (H.obj M) ⟶ H.obj (K ⊗ M) :=
  supportAdj.homEquiv _ _ ambient

end SupportTensor

/-- Take the mate of an explicitly supplied ambient tensor map under the support adjunction.

The ambient map is data rather than a typeclass assumption.  This is the source-independent
interface for tensor products with support; `SupportTensor.ofMonoidal` is the pointwise owner and
this family form is a convenience bridge. -/
@[stacks 0G75 "tensor product with support from an ambient map"]
noncomputable def supportTensorOf
    (supportAdj : P ⊣ H)
    (ambient : ∀ K M : D,
      P.obj ((L.obj K) ⊗ (H.obj M)) ⟶ K ⊗ M)
    (K M : D) :
    (L.obj K) ⊗ (H.obj M) ⟶ H.obj (K ⊗ M) :=
  SupportTensor.ofMonoidal supportAdj K M (ambient K M)

section

variable (pullAdj : L ⊣ P) (supportAdj : P ⊣ H)
variable [L.OplaxMonoidal] [pullAdj.ProjectionFormula]

/-- The ambient tensor map underlying the tensor product with support. -/
@[stacks 0G75 "pushforward-side tensor map with support"]
noncomputable def supportTensorPush (K M : D) :
    P.obj ((L.obj K) ⊗ (H.obj M)) ⟶ K ⊗ M :=
  (pullAdj.projectionFormulaIso K (H.obj M)).inv ≫
    (𝟙 K ⊗ₘ supportAdj.counit.app M)

/-- The canonical tensor product with support, obtained by transposing the ambient tensor map. -/
@[stacks 0G75 "tensor product with support"]
noncomputable def supportTensor (K M : D) :
    (L.obj K) ⊗ (H.obj M) ⟶ H.obj (K ⊗ M) :=
  SupportTensor.ofMonoidal supportAdj K M (supportTensorPush pullAdj supportAdj K M)

end

end CategoryTheory.Adjunction
