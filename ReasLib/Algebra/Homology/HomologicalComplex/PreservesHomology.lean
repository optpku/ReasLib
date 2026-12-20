/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.CanonicalRows
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Functors preserving homology of a homological complex

@stack 015F

Splittings of the canonical cycles--term--image and image--cycles--homology rows give a
fine-grained criterion for an additive functor to preserve homology at one degree.  Injectivity
of the cycles and incoming differential image supplies these splittings.  The resulting
comparison isomorphism is exposed directly at the level of homological complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v₁ v₂ u₁ u₂ w

namespace HomologicalComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable {ι : Type w} {c : ComplexShape ι}

/-- The canonical comparison between homology after applying a homology-preserving functor and
the image of the original homology object. -/
noncomputable def mapHomologyIso
    (K : HomologicalComplex C c) (F : C ⥤ D) [F.Additive] (i : ι)
    [F.PreservesLeftHomologyOf (K.sc i)] :
    ((F.mapHomologicalComplex c).obj K).homology i ≅ F.obj (K.homology i) :=
  (K.sc i).mapHomologyIso F

/-- The homological-complex comparison isomorphism is natural in morphisms of complexes. -/
@[reassoc]
theorem mapHomologyIso_hom_naturality
    {K L : HomologicalComplex C c} (φ : K ⟶ L)
    (F : C ⥤ D) [F.Additive] (i : ι)
    [F.PreservesLeftHomologyOf (K.sc i)] [F.PreservesLeftHomologyOf (L.sc i)] :
    homologyMap ((F.mapHomologicalComplex c).map φ) i ≫ (L.mapHomologyIso F i).hom =
      (K.mapHomologyIso F i).hom ≫ F.map (homologyMap φ i) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor C c i).map φ) F

/-- A homology-preserving functor commutes naturally with homology in a
fixed degree on homological complexes. -/
@[stacks 015F "homological-complex homology comparison"]
noncomputable def mapHomologyFunctorIso
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] (i : ι) :
    F.mapHomologicalComplex c ⋙ homologyFunctor D c i ≅
      homologyFunctor C c i ⋙ F :=
  NatIso.ofComponents (fun K ↦ K.mapHomologyIso F i)
    (fun φ ↦ mapHomologyIso_hom_naturality φ F i)

namespace mapHomologyFunctorIso

/-- The component of the homological-complex homology comparison is the
canonical objectwise comparison. -/
@[simp]
theorem app (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (K : HomologicalComplex C c) (i : ι) :
    (mapHomologyFunctorIso F i).app K = K.mapHomologyIso F i := rfl

end mapHomologyFunctorIso

end HomologicalComplex
