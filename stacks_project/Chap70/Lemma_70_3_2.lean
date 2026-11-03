/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.Preservation.Pullback
import StacksCheckRecall

/-!
# Characterisation of relatively limit-preserving transformations

A transformation of set-valued functors on schemes over a base is limit
preserving if and only if it yields a fibre-product square of sets on every
directed inverse limit of affine schemes over that base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Over

/- Lemma 70.3.2: Let `S` be a scheme. Let `a : F ⟶ G` be a transformation of
functors `(Over S)ᵒᵖ ⥤ Type`. The following are equivalent: `a` is limit
preserving, and for every affine scheme `T` over `S` which is a directed inverse
limit `T = lim T_i` of affine schemes `T_i` over `S`, the diagram of sets with
maps `colim F(T_i) ⟶ F(T)` and `colim G(T_i) ⟶ G(T)` is a fibre product. -/

end AlgebraicGeometry.Scheme.Over
