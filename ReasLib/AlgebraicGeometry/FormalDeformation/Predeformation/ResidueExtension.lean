/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Core
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.ResidueChange
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Scheme

/-!
# Residue-field restriction of a fibre object over `Spec(k)`

A finite field extension `k → l` produces `Spec(l) ⟶ S`, the restriction `x_{l,0}` of an
object over `Spec(k)`, and the morphism `Spec(B) ⟶ Spec(B ×_l k)` in `Over S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open ArtinianLocalAlgCat

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.Predeformation

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
variable (k l : Type u) [Field k] [Algebra Λ k] [Module.Finite Λ k]
  [Field l] [Algebra Λ l] [Module.Finite Λ l]
  [Algebra k l] [IsScalarTower Λ k l] [Module.Finite k l]
variable (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [IsOpenImmersion openImmersion]
variable (kToS : Spec (CommRingCat.of k) ⟶ S) [LocallyOfFiniteType kToS]
variable (X : GroupoidsOver S) (x0 : X.p.Fiber (Over.mk kToS))

/-- The morphism `Spec(l) ⟶ Spec(k)` induced by a finite field extension `k → l`. -/
def residueHom : Spec (CommRingCat.of l) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k l))

/-- The structure morphism `Spec(l) ⟶ S` obtained by composing `residueHom` with `kToS`. -/
def lToS : Spec (CommRingCat.of l) ⟶ S :=
  residueHom k l ≫ kToS

/-- The morphism `Over.mk lToS ⟶ Over.mk kToS` with left component `residueHom`. -/
def residueOverHom : Over.mk (lToS k l kToS) ⟶ Over.mk kToS :=
  Over.homMk (residueHom k l) rfl

/-- The restriction `x_{l,0}` of `x0` to `Spec(l)`, selected by the cleavage of `𝒳`. -/
def restrictResidue : X.p.Fiber (Over.mk (lToS k l kToS)) :=
  Chosen.reindexObj X.p (residueOverHom k l kToS) x0

end AlgebraicGeometry.GroupoidsOver.Predeformation
