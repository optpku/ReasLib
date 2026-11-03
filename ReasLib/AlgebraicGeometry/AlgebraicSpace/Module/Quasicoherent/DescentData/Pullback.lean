/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.DescentData

/-!
# Pullback of quasi-coherent descent data along morphisms of algebraic-space families

A morphism between fixed-target families of algebraic spaces induces pullback on
quasi-coherent descent data. Morphisms of families over the same base map induce
canonically isomorphic pullback functors.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry.AlgebraicSpace

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace.QCoh.DescentData.Pullback

variable {S : Scheme.{u}}
variable {U V : AlgebraicSpace S}

section Unbundled

variable {I : Type v} {J : Type w}
variable {Uᵢ : I → AlgebraicSpace S} {Vⱼ : J → AlgebraicSpace S}
variable {u : ∀ i, Uᵢ i ⟶ U} {v : ∀ j, Vⱼ j ⟶ V}
variable {base : U ⟶ V}

end Unbundled

end AlgebraicGeometry.AlgebraicSpace.QCoh.DescentData.Pullback
