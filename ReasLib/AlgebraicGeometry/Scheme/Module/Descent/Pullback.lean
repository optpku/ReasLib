/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Descent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous.Quasicoherent

/-!
# Pullback of quasi-coherent descent data along morphisms of scheme families

A morphism between fixed-target families of schemes induces pullback on quasi-coherent
descent data. Morphisms of families over the same base map induce canonically isomorphic
pullback functors.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry.Scheme.QCoh.DescentData.Pullback

variable {U V : Scheme.{u}}
variable {I : Type v} {J : Type w}
variable {Uᵢ : I → Scheme.{u}} {Vⱼ : J → Scheme.{u}}
variable {u : ∀ i, Uᵢ i ⟶ U} {v : ∀ j, Vⱼ j ⟶ V}
variable {base : U ⟶ V}

end AlgebraicGeometry.Scheme.QCoh.DescentData.Pullback
