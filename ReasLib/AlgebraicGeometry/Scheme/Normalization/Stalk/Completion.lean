/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Stalk.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Stalk.Quotient
public import ReasLib.RingTheory.AdicCompletion.AlgebraMap
public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import ReasLib.RingTheory.Normalization.Basic

@[expose] public section

/-!
# Completions of normalization stalks

This leaf names the local normalization completion constructions and obtains
their canonical maps from the general `AdicCompletion.extensionMap` API.
-/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry TensorProduct nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Normalization.Stalk

variable (X : Scheme.{u})
variable [QuasiCompact (genericPointSpectrumCoproductTo X)]
variable [QuasiSeparated (genericPointSpectrumCoproductTo X)]

/-- The maximal-ideal completion of the local ring `𝒪_{X,x}`. -/
noncomputable abbrev completion (x : X) : Type u :=
  AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x)

/-- The extension of the maximal ideal of `𝒪_{X,x}` to its canonical ring normalization. -/
noncomputable abbrev normalizationIdeal (x : X) :
    Ideal (Normalization.normalizationRing (X.presheaf.stalk x)) :=
  AdicCompletion.extensionIdeal (S := Normalization.normalizationRing (X.presheaf.stalk x))
    (IsLocalRing.maximalIdeal (X.presheaf.stalk x))

/-- The completion of the canonical ring normalization of `𝒪_{X,x}` along the extended maximal
ideal. -/
noncomputable abbrev normalizationCompletion (x : X) : Type u :=
  AdicCompletion (normalizationIdeal X x) (Normalization.normalizationRing (X.presheaf.stalk x))

/-- The extension of the maximal ideal of `𝒪_{X,x}` to `(ν_*𝒪_{X^ν})_x`. -/
noncomputable abbrev pushforwardIdeal (x : X) : Ideal (pushforward X x) :=
  AdicCompletion.extensionIdeal (S := pushforward X x)
    (IsLocalRing.maximalIdeal (X.presheaf.stalk x))

/-- The completion of `(ν_*𝒪_{X^ν})_x` along the ideal induced by the maximal ideal of
`𝒪_{X,x}`. -/
noncomputable abbrev pushforwardCompletion (x : X) : Type u :=
  AdicCompletion (pushforwardIdeal X x) (pushforward X x)

namespace Completed.Ring

end Completed.Ring

namespace Completed.Pushforward

end Completed.Pushforward

namespace Completed.Ring

end Completed.Ring

namespace Completed.Pushforward

end Completed.Pushforward

/-- The tensor product of the local ring normalization with its completed local ring. -/
noncomputable abbrev normalizationTensor (x : X) : Type u :=
  TensorProduct (X.presheaf.stalk x)
    (Normalization.normalizationRing (X.presheaf.stalk x)) (completion X x)

namespace Completed.Tensor

/-- The normalization tensor product is an algebra over the completed local ring through its
right tensor factor. -/
instance instRightAlgebra (x : X) :
    Algebra (completion X x) (normalizationTensor X x) :=
  Algebra.TensorProduct.rightAlgebra

end Completed.Tensor

variable [Nagata X]

namespace Completed.Tensor

end Completed.Tensor

end AlgebraicGeometry.Scheme.Normalization.Stalk
