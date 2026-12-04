/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.EtaleLocal

/-!
# Étale locality for open immersions

This module re-exports the framework for studying whether a property of
scheme morphisms, such as being an open immersion, can be checked on étale
neighborhoods of the source and target. The framework uses commutative
squares with étale vertical arrows and includes stability under étale
precomposition and base change.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.IsEtaleLocalAtSourceAndTarget

end AlgebraicGeometry.IsEtaleLocalAtSourceAndTarget
