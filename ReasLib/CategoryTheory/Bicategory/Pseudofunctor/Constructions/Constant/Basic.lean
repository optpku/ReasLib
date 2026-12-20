/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# Constant pseudofunctors

The shape-independent constant pseudofunctor and its object, morphism, cell,
and coherence comparison computations.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

namespace Pseudofunctor

universe wJ vJ uJ

variable {B : Type u} [Bicategory.{w, v} B]
variable {J : Type uJ} [Bicategory.{wJ, vJ} J]

section ConstantImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/-- The implementation-level prelax core of the constant pseudofunctor. -/
private def const.prelax (J : Type uJ) [Bicategory.{wJ, vJ} J] (X : B) :
    PrelaxFunctor J B :=
  PrelaxFunctor.mkOfHomFunctors (fun _ ↦ X) fun a b ↦
    (Functor.const (a ⟶ b)).obj (𝟙 X)

/- Proof strategy: unfold `const.prelax`; both sides reduce to unitor naturality and the
triangle coherence law for `𝟙 X`. -/

/- Proof strategy: unfold `const.prelax`; both sides reduce to unitor naturality and the
triangle coherence law for `𝟙 X`. -/

/- Proof strategy: unfold `const.prelax`; all mapped arrows are identities, and the goal is
the standard pentagon-triangle coherence identity. -/

/- Proof strategy: unfold `const.prelax`; normalize mapped identities and apply the left-unitor
triangle coherence identity. -/

/- Proof strategy: unfold `const.prelax`; normalize mapped identities and apply the right-unitor
triangle coherence identity. -/

end Implementation

/- Proof strategy: unfold `const` and project the object field of its constant prelax core. -/

/- Proof strategy: unfold `const` and project the object map of the constant hom functor. -/

/- Proof strategy: unfold `const` and project the morphism map of the constant hom functor. -/

/- Proof strategy: project the `mapId` field of `const`. -/

/- Proof strategy: project the `mapComp` field of `const`. -/

end ConstantImplementation

end Pseudofunctor

end CategoryTheory
