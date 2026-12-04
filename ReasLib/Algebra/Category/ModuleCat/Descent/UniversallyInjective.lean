/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.Algebra.Category.ModuleCat.Descent.BaseExtension
public import ReasLib.Algebra.Category.ModuleCat.Descent.Pushforward
public import ReasLib.LinearAlgebra.UniversallyInjective

/-!
# Module descent and universal injectivity

This module re-exports the base-extension functor to descent data and the
descent pushforward for the extension-of-scalars comonad, together with its
equalizer construction. It also re-exports `LinearMap.UniversallyInjective`,
the condition that a linear map remains injective after tensoring with any
module, and `List.TFAE` for expressing equivalence of a list of propositions.

## References

* The Stacks Project, [Descent for universally injective morphisms](https://stacks.math.columbia.edu/tag/08WE).
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

namespace ModuleCat.DescentPushforward

universe u

end ModuleCat.DescentPushforward

namespace RingHom

universe u

end RingHom
