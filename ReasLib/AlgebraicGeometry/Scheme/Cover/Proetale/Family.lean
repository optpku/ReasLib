/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Proetale

/-!
# Indexed pro-étale covering families
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Scheme.Proetale

variable {T : Scheme.{u}} {ι : Type v}

/-- An indexed family of objects of `Over T` is pro-étale covering when its
arrows generate a presieve in the canonical pro-étale precoverage. -/
abbrev IsCovering (family : ι → Over T) : Prop :=
  CategoryTheory.Presieve.ofArrows (fun index ↦ (family index).left)
      (fun index ↦ (family index).hom) ∈ Scheme.proetalePrecoverage.coverings T

end AlgebraicGeometry.Scheme.Proetale
