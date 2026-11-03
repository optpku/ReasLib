/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.PowerQuotient.Module.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.InternalHom

/-!
# Morphisms between completions of coherent modules

The ideal-power quotients of an internal-Hom sheaf form a canonical inverse system of global
sections. Evaluation at every quotient stage gives a comparison from its inverse limit to
morphisms between the corresponding completed coherent modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace CoherentCompletionFunctor

end CoherentCompletionFunctor

namespace AlgebraicGeometry.Scheme.CoherentCompletion

end AlgebraicGeometry.Scheme.CoherentCompletion
