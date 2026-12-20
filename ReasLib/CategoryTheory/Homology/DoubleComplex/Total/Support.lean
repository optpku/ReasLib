/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Support projections on total complexes

This leaf contains the shape-polymorphic construction which cuts a total-complex summand down to
an arbitrary set of bidegrees.  It is deliberately independent of filtrations, convergence, and
the cochain-specific coordinate choices used by the spectral-sequence API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe u v w₁ w₂ w

namespace HomologicalComplex₂

section

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {I₁ : Type w₁} {I₂ : Type w₂} {I : Type w}
variable {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {c : ComplexShape I}
variable [TotalComplexShape c₁ c₂ c] [DecidableEq I]
variable (K : HomologicalComplex₂ C c₁ c₂) [K.HasTotal c]

namespace Total.Support

/-- The endomorphism of total degree `n` retaining exactly the bidegrees in `support`. -/
@[stacks 0130 "support cutoff on a total complex"]
noncomputable def cutoff (support : Set (I₁ × I₂)) (n : I) :
    (K.total c).X n ⟶ (K.total c).X n :=
  K.totalDesc fun i j h ↦
    @ite _ ((i, j) ∈ support) (Classical.propDecidable _) (K.ιTotal c i j n h) 0

section HasImages

variable [HasImages C]

/-- The image subobject cut out by a set of bidegrees in a fixed total degree. -/
@[stacks 0130 "support stage of a total complex"]
noncomputable abbrev stage (support : Set (I₁ × I₂)) (n : I) :
    Subobject ((K.total c).X n) :=
  imageSubobject (cutoff K support n)

end HasImages

section Maps

variable {K L : HomologicalComplex₂ C c₁ c₂}
variable [K.HasTotal c] [L.HasTotal c]

section StageMaps

variable [HasImages C]

end StageMaps

end Maps

end Total.Support

end

end HomologicalComplex₂
