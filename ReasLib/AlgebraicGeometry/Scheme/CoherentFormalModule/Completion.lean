/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Category
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.PowerQuotient.Module
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject

/-!
# Completion of coherent modules

The completion functor is built explicitly from the inverse system of ideal-power quotient
module sheaves. Its object and morphism data are therefore available independently of the
proofs that the stages are coherent and satisfy the formal-module axioms.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentCompletion

variable {X : Scheme.{u}} [IsNoetherian X]

end AlgebraicGeometry.Scheme.CoherentCompletion

namespace CoherentCompletionFunctor

end CoherentCompletionFunctor
