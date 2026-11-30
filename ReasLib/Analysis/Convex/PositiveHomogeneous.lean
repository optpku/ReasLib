module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Basic.Real.Basic

public section

universe u v

/-- An operator between real scalar-action spaces is positively homogeneous when it commutes with
scalar multiplication by every positive real scalar. -/
@[expose] def PositivelyHomogeneous {X : Type u} {Y : Type v} [SMul ℝ X] [SMul ℝ Y] (T : X → Y) : Prop :=
  ∀ (x : X) (a : ℝ), 0 < a → T (a • x) = a • T x

namespace PositivelyHomogeneous

variable {X : Type u} {Y : Type v} [SMul ℝ X] [SMul ℝ Y] {T : X → Y}

/-- A positively homogeneous operator maps a positive scalar multiple to the corresponding
scalar multiple of the image. -/
theorem map_smul_of_pos (hT : PositivelyHomogeneous T) {a : ℝ} (ha : 0 < a) (x : X) :
    T (a • x) = a • T x :=
  hT x a ha

end PositivelyHomogeneous
