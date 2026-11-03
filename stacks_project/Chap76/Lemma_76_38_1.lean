/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSubobject.Etale
import StacksCheckRecall

/-!
# Pushing finite type ideals along quasi-compact separated étale morphisms

On a quasi-compact quasi-separated algebraic space, a finite type quasi-coherent
ideal on the source of a quasi-compact separated étale morphism that avoids the
preimage of a quasi-compact open subspace is, after multiplying by another finite
type quasi-coherent ideal, the inverse image of a finite type quasi-coherent
ideal on the target that avoids the open subspace.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 76.38.1: Let `S` be a scheme. Let `X` be a quasi-compact and
quasi-separated algebraic space over `S`. Let `φ : W ⟶ X` be a quasi-compact
separated étale morphism. Let `U ⊂ X` be a quasi-compact open subspace. Let
`I ⊂ 𝒪_W` be a finite type quasi-coherent sheaf of ideals such that
`V(I) ∩ φ⁻¹(U) = ∅`. Then there exists a finite type quasi-coherent sheaf of
ideals `J ⊂ 𝒪_X` such that `V(J) ∩ U = ∅`, and `φ⁻¹(J) 𝒪_W = I * I'` for some
finite type quasi-coherent ideal `I' ⊂ 𝒪_W`. -/

end AlgebraicGeometry.AlgebraicSpace
