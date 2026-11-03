/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LinearSystem.UniversalDivisor
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Sections
public import stacks_project.Chap33.Lemma_33_47_1
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct

noncomputable section

namespace AlgebraicGeometry.LinearSystem

variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k V] {r : ℕ}

/-- The `k`-module structure on global sections induced by the structure morphism to `Spec(k)`,
retained for the unbundled linear-map compatibility surface. -/
noncomputable instance schemeModuleSectionsModuleOverBaseField
    (X : Over (Spec (CommRingCat.of k))) (ℒ : X.left.Modules) :
    Module k Γ(ℒ, ⊤) :=
  Scheme.Hom.globalSectionsModuleOverField X.hom ℒ

end AlgebraicGeometry.LinearSystem

/- Situation 33.47.2: a finite-dimensional linear system with a chosen basis defines a universal
divisor on affine parameter space times `X`; over every field-valued parameter its fibre is the
zero scheme of the corresponding base-changed section, and a property holds for general vectors
when one nonempty Zariski-open parameter locus works over every field extension. -/

#check
  (@AlgebraicGeometry.LinearSystem.HoldsForGeneralVector :
    ∀ {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V] {r : ℕ}
      (_ : Module.Basis (Fin r) k V)
      (_ : ∀ (K : Type) [Field K] [Algebra k K], V ⊗[k] K → Prop), Prop)
