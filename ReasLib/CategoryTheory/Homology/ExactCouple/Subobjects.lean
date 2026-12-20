/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Homology/ExactCouple.lean
-/

module

public import Mathlib.CategoryTheory.Abelian.Exact
public import ReasLib.CategoryTheory.Homology.ExactCouple
public import ReasLib.CategoryTheory.Subobject.Image
public import ReasLib.CategoryTheory.Subobject.Kernel
import Mathlib.CategoryTheory.Abelian.Refinements
import ReasLib.CategoryTheory.Subobject.Limits
import ReasLib.Tactic.StacksAttribute

/-! # Images and kernels in an exact couple -/

@[expose] public section

namespace CategoryTheory.ExactCouple

open Limits Category Preadditive

variable {C : Type*} [Category* C] [Abelian C] (X : ExactCouple C)

/-- `Ker d = f⁻¹(Ker g)`, as subobjects of `E`. -/
@[stacks 011R "(1) `Ker d = f⁻¹(Ker g)`"]
lemma kernelSubobject_d_eq_pullback_kernelSubobject :
    kernelSubobject X.d = (Subobject.pullback X.f).obj (kernelSubobject X.g) := by
  rw [Subobject.pullback_kernelSubobject, d_def]

/-- `Ker d = f⁻¹(Im α)`, as subobjects of `E`. -/
@[stacks 011R "(1) `Ker d = f⁻¹(Im α)`"]
lemma kernelSubobject_d_eq_pullback_imageSubobject :
    kernelSubobject X.d = (Subobject.pullback X.f).obj (imageSubobject X.α.asHom) := by
  have h := (ShortComplex.exact_iff_image_eq_kernel _).1 X.exact_α
  dsimp only at h
  rw [kernelSubobject_d_eq_pullback_kernelSubobject, h]

/-- `Im d = g(Im f)`, as subobjects of `E`. -/
@[stacks 011R "(2) `Im d = g(Im f)`"]
lemma imageSubobject_d_eq_exists_imageSubobject :
    imageSubobject X.d = (Subobject.exists X.g).obj (imageSubobject X.f) := by
  rw [d_def, Subobject.imageSubobject_comp_eq_exists]

/-- `Im d = g(Ker α)`, as subobjects of `E`. -/
@[stacks 011R "(2) `Im d = g(Ker α)`"]
lemma imageSubobject_d_eq_exists_kernelSubobject :
    imageSubobject X.d = (Subobject.exists X.g).obj (kernelSubobject X.α.asHom) := by
  have h := (ShortComplex.exact_iff_image_eq_kernel _).1 X.exact_f
  dsimp only at h
  rw [imageSubobject_d_eq_exists_imageSubobject, h]

/-- `Im(α^{n+1}) ⊆ Im(α^n)`, as subobjects of `A`. -/
lemma imageSubobject_pow_succ_le (n : ℕ) :
    imageSubobject (X.α ^ (n + 1)).asHom ≤ imageSubobject (X.α ^ n).asHom := by
  rw [pow_succ_eq]; exact imageSubobject_comp_le _ _

/-- `Ker(α^n) ⊆ Ker(α^{n+1})`, as subobjects of `A`. -/
lemma kernelSubobject_pow_le_succ (n : ℕ) :
    kernelSubobject (X.α ^ n).asHom ≤ kernelSubobject (X.α ^ (n + 1)).asHom := by
  rw [pow_succ_eq']; exact kernelSubobject_comp_le _ _

/-! ### Functoriality of the derived couple -/

end CategoryTheory.ExactCouple
