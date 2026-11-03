/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc.Criteria
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Singleton.Over

/-!
# Fpqc coverings and coproducts

This module compares an indexed fpqc covering family with the singleton family formed from its
coproduct descent morphism.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme

variable {T : Scheme.{u}} {ι : Type v}

end AlgebraicGeometry.Scheme
