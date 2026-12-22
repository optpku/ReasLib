/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Algebra

/-!
# Graded module sheaves

This leaf owns right modules over an algebra sheaf graded by a small additive monoid on an arbitrary
ringed site,
together with their category and the forgetful functor to graded module sheaves.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable {ι : Type} [AddMonoid ι]

/-- Definition 24.4.1 (1): a graded module sheaf over `𝒜` is a degreewise family of
`𝒪`-module sheaves with a restriction-compatible right graded `𝒜`-action satisfying associativity
and the unit law. -/
@[stacks 0FQZ]
structure GradedModuleSheaf (𝒜 : GradedAlgebraSheaf 𝒪 ι) where
  /-- The degreewise family of `𝒪`-module sheaves. -/
  obj : ι → SheafOfModules.{max u v, v, u, max u v} (Sheaf.ringSheafOfComm 𝒪)
  /-- The degreewise right action on local sections. -/
  smul (n m : ι) (U : Cᵒᵖ) :
      letI : CommRing ((Sheaf.ringSheafOfComm 𝒪).obj.obj U) :=
        inferInstanceAs (CommRing (𝒪.obj.obj U))
      (obj n).val.obj U →ₗ[(Sheaf.ringSheafOfComm 𝒪).obj.obj U]
        (𝒜 m).val.obj U →ₗ[(Sheaf.ringSheafOfComm 𝒪).obj.obj U] (obj (n + m)).val.obj U
  /-- The action maps commute with restriction. -/
  map_smul {n m : ι} {U V : Cᵒᵖ} (f : U ⟶ V)
      (x : (obj n).val.obj U) (a : (𝒜 m).val.obj U) :
      (((obj (n + m)).val.map f).hom) (smul n m U x a) =
        smul n m V (((obj n).val.map f).hom x) (((𝒜 m).val.map f).hom a)
  /-- The action is associative with the graded multiplication on `𝒜`. -/
  smul_assoc (n m l : ι) (U : Cᵒᵖ)
      (x : (obj n).val.obj U) (a : (𝒜 m).val.obj U) (b : (𝒜 l).val.obj U) :
      HEq (smul (n + m) l U (smul n m U x a) b)
        (smul n (m + l) U x (𝒜.mul U m l a b))
  /-- The degree-zero unit section acts trivially. -/
  smul_one (n : ι) (U : Cᵒᵖ) (x : (obj n).val.obj U) :
      HEq (smul n 0 U x (𝒜.one U)) x

namespace GradedModuleSheaf

/-- Scoped notation for the category of graded right modules over a graded algebra sheaf. -/
scoped[SheafOfModules.RingedSite.GradedModuleSheaf] notation:max "Mod(" 𝒜:arg ")" =>
  _root_.SheafOfModules.RingedSite.GradedModuleSheaf 𝒜

end GradedModuleSheaf

open scoped SheafOfModules.RingedSite.GradedModuleSheaf

/-- A graded module sheaf evaluates to its degreewise module-sheaf family. -/
instance instCoeFun (𝒜 : GradedAlgebraSheaf 𝒪 ι) :
    CoeFun (Mod(𝒜))
      (fun _ ↦ ι → SheafOfModules.{max u v, v, u, max u v} (Sheaf.ringSheafOfComm 𝒪)) where
  coe ℳ := ℳ.obj

namespace GradedModuleSheaf

/-- The underlying graded object of a graded module sheaf. -/
def toGradedObject {𝒜 : GradedAlgebraSheaf 𝒪 ι} (ℳ : GradedModuleSheaf 𝒜) :
    GradedObject ι (SheafOfModules.{max u v, v, u, max u v} (Sheaf.ringSheafOfComm 𝒪)) :=
  ℳ.obj

/-- A graded module sheaf coerces to its underlying graded object. -/
instance instCoeOut {𝒜 : GradedAlgebraSheaf 𝒪 ι} :
    CoeOut (Mod(𝒜))
      (GradedObject ι (SheafOfModules.{max u v, v, u, max u v} (Sheaf.ringSheafOfComm 𝒪))) where
  coe ℳ := ℳ.toGradedObject

/-- The degree-`n` local sections of a graded module sheaf. -/
abbrev sections {𝒜 : GradedAlgebraSheaf 𝒪 ι} (ℳ : Mod(𝒜)) (U : Cᵒᵖ) (n : ι) :
    Type (max u v) :=
  (ℳ n).val.obj U

/-- Definition 24.4.1 (2): a homomorphism of graded module sheaves is a degreewise family of
`𝒪`-module sheaf morphisms compatible with the graded action. -/
@[stacks 0FQZ, ext]
structure Hom {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    (ℳ 𝒩 : Mod(𝒜)) where
  /-- The degreewise module-sheaf maps. -/
  hom (n : ι) : ℳ n ⟶ 𝒩 n
  /-- Compatibility with the right action. -/
  comm (n m : ι) (U : Cᵒᵖ) (x : ℳ.sections U n) (a : 𝒜.sections U m) :
      ((hom (n + m)).val.app U).hom (ℳ.smul n m U x a) =
        𝒩.smul n m U (((hom n).val.app U).hom x) a

/-- A graded module sheaf homomorphism evaluates degreewise. -/
instance instCoeFunHom {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    (ℳ 𝒩 : Mod(𝒜)) : CoeFun (Hom ℳ 𝒩) (fun _ ↦ ∀ n : ι, ℳ n ⟶ 𝒩 n) where
  coe f := f.hom

namespace Hom

end Hom

/-- The category of graded module sheaves, retained as a named API for source-facing uses. -/
@[stacks 0FQZ]
abbrev moduleCategory (𝒜 : GradedAlgebraSheaf 𝒪 ι) := Mod(𝒜)

end GradedModuleSheaf

end

end SheafOfModules.RingedSite
