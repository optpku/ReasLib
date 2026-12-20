/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Hypersurface
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.FieldPoint

/-!
# Coordinate projection on field-valued points of a hypersurface

`IsCoordinateProjectionOnFieldPoints` specifies how a morphism from a
hypersurface in projective three-space to the projective line acts on points
over field extensions of the base. For coordinates `(x₀ : x₁ : x₂ : x₃)`
satisfying the hypersurface equation, the morphism sends the point to
`(x₀ : x₁)` whenever the first two coordinates are not both zero.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.ProjectiveSpace.Hypersurface

/-- A morphism `X ⟶ P^1_k` matches `(x0 : x1 : x2 : x3) ↦ (x0 : x1)` on
field-valued points of the hypersurface whenever `x0` or `x1` is nonzero. -/
def IsCoordinateProjectionOnFieldPoints {k : Type u} [Field k] {d : ℕ}
    (F : MvPolynomial (Fin 4) k) (hF : F ∈ ProjectiveSpace.grading k 3 d)
    (f : scheme 3 d F hF ⟶ ProjectiveSpace.scheme k 1) : Prop :=
  ∀ {L : Type u} [Field L] (φ : k →+* L)
    (v : Fin 4 → L) (hv : v ≠ 0) (w : Fin 2 → L) (hw : w ≠ 0),
    MvPolynomial.eval₂ φ v F = 0 → w 0 = v 0 → w 1 = v 1 →
      ∀ g : Spec (CommRingCat.of L) ⟶ scheme 3 d F hF,
        g ≫ closedImmersion 3 d F hF = ProjectiveSpace.homOf φ hv →
          g ≫ f = ProjectiveSpace.homOf φ hw

end AlgebraicGeometry.ProjectiveSpace.Hypersurface
