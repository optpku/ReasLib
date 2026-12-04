/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.UnramifiedExtension

/-!
# Function fields and unramified extensions

This module re-exports the construction of the geometric generic point from the
separable closure of the function field and the induced map on étale fundamental
groups. It also re-exports the definition of unramifiedness via normalization and
the construction of the maximal unramified extension inside the separable closure.
-/

@[expose] public section
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.FunctionFieldExtension
universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
