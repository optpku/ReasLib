/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Galois normal closures

The normal closure of a separable extension of `F` in a normal ambient extension of `F`
is Galois over `F`. The images of the separable extension under the `F`-algebra maps into
the ambient field all lie in its separable closure, so their supremum is separable over `F`.
-/

@[expose] public section

universe u v w

open IntermediateField

namespace IntermediateField.normalClosure

variable {F : Type u} {E : Type v} {K : Type w}
variable [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]

/-- The normal closure of a separable extension in a normal ambient extension is Galois. -/
theorem isGalois_of_isSeparable [Algebra.IsSeparable F E] [Normal F K] :
    IsGalois F (IntermediateField.normalClosure F E K) :=
  _root_.IsGalois.normalClosure_of_isSeparable F E K

end IntermediateField.normalClosure
