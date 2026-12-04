/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Impurity.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Stalk.Henselization
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Impurity.Over
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Impurity.Limit
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.Henselization

/-!
# Imports for impurity over a henselian local base

This module gathers the étale, base change, and limit imports for impurity
together with the henselization of a scheme stalk and the pointed étale
presentation of henselizations. The stalk construction gives a canonical map
from the spectrum of a chosen henselization to the original scheme. The
Mathlib import provides a way to state that a list of propositions are equivalent.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Impurity

end AlgebraicGeometry.Scheme.Modules.Impurity
