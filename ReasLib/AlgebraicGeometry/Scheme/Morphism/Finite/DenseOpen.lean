/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Finite.Criteria
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.DenseOpen
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.QuasiFinite

/-!
# Extending finiteness from a dense open

A flat proper morphism is finite when its restriction to a dense open is finite and either the
morphism is locally of finite presentation or the open is retrocompact.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.IsFinite

end AlgebraicGeometry.IsFinite
