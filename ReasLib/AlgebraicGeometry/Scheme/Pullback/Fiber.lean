/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.Extension

/-!
# Pair-fibres of scheme pullbacks

The pair-fibre of a `Triplet` is the set of points of `X ×_S Y` lying over a
fixed compatible pair, together with its identification with the spectrum of
the tensor product of residue fields.
-/

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Pullback

variable {X Y S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}

namespace Triplet

/-- The pair-fibre of a pullback triplet `T`, consisting of those points of
`X ×_S Y` that project to `T.x` and `T.y`. -/
def fiber (T : Triplet f g) : Set (pullback f g : Scheme) :=
  {w | pullback.fst f g w = T.x ∧ pullback.snd f g w = T.y}

/-- The concrete map from the pair-fibre of `T` to `Spec T.tensor`. -/
noncomputable def fiberToSpec (T : Triplet f g) : T.fiber → Spec T.tensor :=
  fun w =>
    Spec.map (tensorCongr (Triplet.ext w.2.1 w.2.2)).inv (SpecOfPoint w.1)

/-- The concrete map from `Spec T.tensor` to the pair-fibre of `T`. -/
noncomputable def specToFiber (T : Triplet f g) : Spec T.tensor → T.fiber :=
  fun p =>
    ⟨T.SpecTensorTo p, ⟨T.fst_SpecTensorTo_apply p, T.snd_SpecTensorTo_apply p⟩⟩

end Triplet

end AlgebraicGeometry.Scheme.Pullback
