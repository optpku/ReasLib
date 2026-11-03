/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal.Descent
import StacksCheckRecall

/-!
@stack 0ALK

# Lemma 15.90.17

Maps whose kernel and cokernel are ideal-power torsion descend through flat
base change when the map is an isomorphism modulo the finitely generated
ideal.  The recalls below retain both orientations of the map and the
canonical kernel and cokernel comparisons attached to a chosen descent.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

noncomputable section

namespace LocalizedModule.Away.FormalGluing

variable {R S : Type u} [CommRing R] [CommRing S]

/- Lemma 15.90.17 (0ALK), first orientation: a map into a base-changed
module descends, and its kernel and cokernel are the base changes of those
of the descended map. -/

variable (σ : R →+* S) (I : Ideal R) (hI : I.FG) (hflat : σ.Flat)
variable (hquot : Function.Bijective (σ.quotientByIdeal I))
variable (N : ModuleCat.{u} R) (M' : ModuleCat.{u} S)
variable (α : M' ⟶ (ModuleCat.extendScalars σ).obj N)
variable (hker : Module.IsIdealPowerTorsion
  (Ideal.map σ I) (kernel α : ModuleCat.{u} S))
variable (hcoker : Module.IsIdealPowerTorsion
  (Ideal.map σ I) (cokernel α : ModuleCat.{u} S))

variable {M : ModuleCat.{u} R} (ψ : M ⟶ N)
variable (e : (ModuleCat.extendScalars σ).obj M ≅ M')
variable (hcomm :
  CommSq e.hom ((ModuleCat.extendScalars σ).map ψ) α (𝟙 _))

/- Lemma 15.90.17 (0ALK), second orientation: a map out of a base-changed
module descends, with the analogous kernel and cokernel comparisons. -/

variable (N' : ModuleCat.{u} S)
variable (β : (ModuleCat.extendScalars σ).obj M ⟶ N')
variable (hker' : Module.IsIdealPowerTorsion
  (Ideal.map σ I) (kernel β : ModuleCat.{u} S))
variable (hcoker' : Module.IsIdealPowerTorsion
  (Ideal.map σ I) (cokernel β : ModuleCat.{u} S))

variable {N₀ : ModuleCat.{u} R} (ψ' : M ⟶ N₀)
variable (e' : (ModuleCat.extendScalars σ).obj N₀ ≅ N')
variable (hcomm' :
  CommSq ((ModuleCat.extendScalars σ).map ψ') β e'.hom (𝟙 _))

end LocalizedModule.Away.FormalGluing
