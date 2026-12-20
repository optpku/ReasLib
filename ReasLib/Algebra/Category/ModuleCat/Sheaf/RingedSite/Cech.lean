/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Over
import Mathlib.Tactic.CrossRefAttribute

/-!
# Čech complexes for modules on a ringed site

This leaf owns the coefficient-sensitive part of the Čech construction.  The covering family is
an indexed family in the slice `Over U`; the construction first changes scalars from the values of
the ring sheaf to the base ring `𝒪(U)`, and then uses Mathlib's coefficient-independent
`CategoryTheory.cechComplexFunctor`.

The owner is deliberately site-generic.  Ringed spaces and other geometric sites should only
provide the specialization of the ring sheaf and the chosen family.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits
open CategoryTheory.Limits.FormalCoproduct

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/- The identity object of `Over U` is terminal, hence its opposite is initial. -/

/-- The canonical initial object used to view every presheaf module on `C` as a presheaf of
`𝒪(U)`-modules on `Over U`. -/
abbrev overInitial (U : C) :
    Limits.IsInitial (op (Over.mk (𝟙 U))) :=
  Over.mkIdTerminal.op

/-- The presheaf on `Over U` of `𝒪(U)`-modules obtained from a presheaf of `𝒪`-modules by
restriction of scalars along the maps `𝒪(U) ⟶ 𝒪(V)`. -/
@[stacks 01EI "ringed-site sections on a slice"]
abbrev sectionsOnOver
    (𝒪 : Sheaf J RingCat) (U : C) :
    PresheafOfModules.{w} 𝒪.obj ⥤
      (Over U)ᵒᵖ ⥤ ModuleCat.{w} (𝒪.obj.obj (op U)) :=
  PresheafOfModules.pushforward₀ (Over.forget U) 𝒪.obj ⋙
    PresheafOfModules.forgetToPresheafModuleCat
      (op (Over.mk (𝟙 U))) (overInitial U)

/-- The Čech cochain-complex functor for a presheaf of `𝒪`-modules and an indexed family in
`Over U`.  The coefficient ring is `𝒪(U)`, obtained by restriction of scalars before applying
Mathlib's canonical `cechComplexFunctor`. -/
@[stacks 01EI "ringed-site module Cech complex"]
abbrev cechComplex
    (𝒪 : Sheaf J RingCat) (U : C)
    [HasFiniteProducts (Over U)] {ι : Type w} (family : ι → Over U) :
    PresheafOfModules.{w} 𝒪.obj ⥤
      CochainComplex (ModuleCat.{w} (𝒪.obj.obj (op U))) ℕ :=
  sectionsOnOver 𝒪 U ⋙ cechComplexFunctor family

/-- The degree-`p` Čech cohomology object of a presheaf of `𝒪`-modules on a ringed site. -/
@[stacks 01EI "ringed-site module Cech cohomology"]
abbrev cechCohomology
    (𝒪 : Sheaf J RingCat) (U : C)
    [HasFiniteProducts (Over U)] {ι : Type w} (family : ι → Over U)
    (M : PresheafOfModules.{w} 𝒪.obj) (p : ℕ) :
    ModuleCat.{w} (𝒪.obj.obj (op U)) :=
  (HomologicalComplex.homologyFunctor
      (ModuleCat.{w} (𝒪.obj.obj (op U))) (ComplexShape.up ℕ) p).obj
    ((cechComplex 𝒪 U family).obj M)

namespace Cech

section SheafCohomology

variable (𝒪 : Sheaf J RingCat) (U : C) [HasFiniteProducts (Over U)]
variable {ι : Type w} (family : ι → Over U)

end SheafCohomology

variable {D : Type u} [Category.{u} D] {K : GrothendieckTopology D}
variable (𝒪 : Sheaf K RingCat) (U : D) [HasFiniteProducts (Over U)]
variable {ι : Type u} (family : ι → Over U)

/-- The index set of the degree-`n` intersections in the Čech nerve of `family`. -/
@[stacks 01EL "Cech intersection indices"]
abbrev Index (n : ℕ) :=
  ((FormalCoproduct.mk _ family).cech.obj (op (SimplexCategory.mk n))).I

/-- The underlying site object of a degree-`n` intersection in the Čech nerve. -/
@[stacks 01EL "Cech intersection objects"]
abbrev intersection (n : ℕ) (i : Index U family n) : D :=
  ((FormalCoproduct.mk _ family).cech.obj (op (SimplexCategory.mk n))).obj i |>.left

/-- The free representable presheaf module associated with one Čech intersection. -/
@[stacks 01EL "free module on a Cech intersection"]
noncomputable abbrev freeSummand (n : ℕ) (i : Index U family n) :
    PresheafOfModules.{u} 𝒪.obj :=
  (yoneda ⋙ PresheafOfModules.free 𝒪.obj).obj (intersection U family n i)

/-- The module-valued Čech complex, viewed degreewise in additive commutative groups. -/
@[stacks 01EL "underlying additive ringed-site Cech complex"]
noncomputable abbrev additiveComplex :
    PresheafOfModules.{u} 𝒪.obj ⥤ CochainComplex AddCommGrpCat.{u} ℕ :=
  cechComplex 𝒪 U family ⋙
    (forget₂ (ModuleCat.{u} (𝒪.obj.obj (op U))) AddCommGrpCat.{u}).mapHomologicalComplex
      (ComplexShape.up ℕ)

/-- The module of sections on one degree-`n` Čech intersection. -/
abbrev moduleSummand (F : PresheafOfModules.{u} 𝒪.obj) (n : ℕ) (i : Index U family n) :
    ModuleCat.{u} (𝒪.obj.obj (op U)) :=
  ((sectionsOnOver 𝒪 U).obj F).obj
    (op (((FormalCoproduct.mk _ family).cech.obj (op (SimplexCategory.mk n))).obj i))

/-- The underlying additive group of sections on one degree-`n` Čech intersection. -/
abbrev additiveSummand (F : PresheafOfModules.{u} 𝒪.obj) (n : ℕ) (i : Index U family n) :
    AddCommGrpCat.{u} :=
  (forget₂ (ModuleCat.{u} (𝒪.obj.obj (op U))) AddCommGrpCat.{u}).obj
    (moduleSummand 𝒪 U family F n i)

end Cech

end SheafOfModules.RingedSite

end
