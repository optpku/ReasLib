/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Descent.UniversallyInjective
public import ReasLib.LinearAlgebra.UniversallyInjective.FaithfullyFlat

/-!
# Base change and universal injectivity in module descent

This module gathers constructions for extension of scalars and pushforward in
module descent, together with results on universal injectivity. In particular,
it re-exports the result that the algebra map of a faithfully flat algebra
remains injective after tensoring with any module.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

namespace ModuleCat.DescentPushforward

universe u

end ModuleCat.DescentPushforward
