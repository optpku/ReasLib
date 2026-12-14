/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective
public import ReasLib.CategoryTheory.Filtration.Complex.Finite
public import ReasLib.CategoryTheory.Filtration.FinitePreadditive
public import ReasLib.CategoryTheory.Filtration.Strict
public import ReasLib.CategoryTheory.Filtration.FiniteInjective.Factor
public import ReasLib.CategoryTheory.Filtration.FiniteBiproduct
import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Lifting into bounded-below filtered-injective cochain complexes

This is the filtered analogue of `CochainComplex.InjectivePlus` lifting. It exposes homotopy
and strict cochain lifts into a `FilteredInjectivePlus` target along a filtered
quasi-isomorphism of complexes of finite filtered objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FilteredInjectivePlus

/-- The underlying target complex of a bounded-below filtered-injective complex. -/
abbrev target (I : FilteredInjectivePlus C) :
    CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ :=
  (FilteredInjectivePlus.ι C).obj I

/-- Ambient terms of a finite filtered complex, without using its law fields. -/
abbrev terms (K : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ) :
    ℤ → DecreasingFilteredObject C := fun n ↦ (K.X n).obj

/-- Ambient consecutive differentials of a finite filtered complex. -/
abbrev differential (K : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ) :
    ∀ n : ℤ, (terms K n).obj ⟶ (terms K (n + 1)).obj :=
  fun n ↦ (K.d n (n + 1)).hom.hom

/-- Ambient components of a cochain map. -/
abbrev components {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ} (f : K ⟶ L) :
    ∀ n : ℤ, (terms K n).obj ⟶ (terms L n).obj := fun n ↦ (f.f n).hom.hom

namespace StrictLift

open DecreasingFilteredObject.Finite.FilteredInjective

/-- The ambient data of a consecutive differential; the complex laws are not data inputs. -/
abbrev Differential (K : ℤ → DecreasingFilteredObject C) :=
  ∀ n : ℤ, (K n).obj ⟶ (K (n + 1)).obj

/-- Ambient degreewise maps, before bundling filtration or cochain laws. -/
abbrev Components (K L : ℤ → DecreasingFilteredObject C) := ∀ n : ℤ, (K n).obj ⟶ (L n).obj

/-- The preceding differential, transported only by the integer identity `(n-1)+1=n`. -/
def prevD (K : ℤ → DecreasingFilteredObject C) (d : Differential K) (n : ℤ) :
    (K (n - 1)).obj ⟶ (K n).obj :=
  d (n - 1) ≫ eqToHom (congrArg (fun j ↦ (K j).obj) (by omega : (n - 1) + 1 = n))

/-- The explicit ambient relation matrix `[[d_K,0],[-α,d_L]]`. -/
def relation (K L : ℤ → DecreasingFilteredObject C) (dK : Differential K) (dL : Differential L)
    (α : Components K L) (n : ℤ) :
    (K n).obj ⊞ (L (n - 1)).obj ⟶ (K (n + 1)).obj ⊞ (L n).obj :=
  biprod.desc (biprod.lift (dK n) (-α n)) (biprod.lift 0 (prevD L dL n))

/-- The generator map `[α,d_L]` in the next degree. -/
def generators (K L : ℤ → DecreasingFilteredObject C) (dL : Differential L)
    (α : Components K L) (n : ℤ) :
    (K (n + 1)).obj ⊞ (L n).obj ⟶ (L (n + 1)).obj :=
  biprod.desc (α (n + 1)) (dL n)

/-- The quotient-filtered obstruction object uses the actual ambient relation matrix.
Its construction contains no admitted filtration-preservation or zero-composite proof. -/
def obstructionSource (K L : ℤ → DecreasingFilteredObject C) (dK : Differential K)
    (dL : Differential L) (α : Components K L) (n : ℤ) : DecreasingFilteredObject C :=
  (DecreasingFilteredObject.binaryBiproduct (K (n + 1)) (L n)).pushforward
    (cokernel.π (relation K L dK dL α n))

/-- Total ambient descent of the generator map. Compatibility is checked by the descent
itself; no admitted `relation ≫ generators = 0` certificate enters its data. -/
def obstructionMap (K L : ℤ → DecreasingFilteredObject C) (dK : Differential K)
    (dL : Differential L) (α : Components K L) (n : ℤ) :
    (obstructionSource K L dK dL α n).obj ⟶ (L (n + 1)).obj :=
  cokernelDescOrZero (relation K L dK dL α n) (generators K L dL α n)

/-- The next ambient component is the actual objectwise extension of the total descent of
`[γ,β d_I]`. All arguments here are data. No recursively admitted law is used by any choice. -/
def next (I : FilteredInjectivePlus C) (K L : ℤ → DecreasingFilteredObject C)
    (dK : Differential K) (dL : Differential L) (α : Components K L)
    (γ : Components K (terms (target I))) (n : ℤ)
    (β : (L n).obj ⟶ (terms (target I) n).obj) :
    (L (n + 1)).obj ⟶ (terms (target I) (n + 1)).obj :=
  letI : DecreasingFilteredObject.IsFilteredInjective ((target I).X (n + 1)).obj := I.property _
  extendHom (I := (target I).X (n + 1)) (obstructionSource K L dK dL α n) (L (n + 1))
    (cokernelDescOrZero (relation K L dK dL α n)
      (biprod.desc (γ (n + 1)) (β ≫ differential (target I) n)))
    (obstructionMap K L dK dL α n)

/-- Reindex an ambient component by a proved equality of integer degrees. -/
def transport (I : FilteredInjectivePlus C) (L : ℤ → DecreasingFilteredObject C) {i j : ℤ}
    (h : i = j) (f : (L i).obj ⟶ (terms (target I) i).obj) :
    (L j).obj ⟶ (terms (target I) j).obj :=
  eqToHom (congrArg (fun n ↦ (L n).obj) h.symm) ≫ f ≫
    eqToHom (congrArg (fun n ↦ (terms (target I) n).obj) h)

/-- The ambient recursion starts at zero in degree `a-1`, then evaluates the explicit
`next` operation. The cutoff and cochain hypotheses occur only in the correctness laws. -/
def iterate (I : FilteredInjectivePlus C) (K L : ℤ → DecreasingFilteredObject C)
    (dK : Differential K) (dL : Differential L) (α : Components K L)
    (γ : Components K (terms (target I))) (a : ℤ) :
    (k : ℕ) → (L (a - 1 + k)).obj ⟶ (terms (target I) (a - 1 + k)).obj
  | 0 => 0
  | k + 1 => by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
        next I K L dK dL α γ (a - 1 + k) (iterate I K L dK dL α γ a k)

/-- The actual ambient component, with literal zero maps below the specified cutoff. -/
def component (I : FilteredInjectivePlus C) (K L : ℤ → DecreasingFilteredObject C)
    (dK : Differential K) (dL : Differential L) (α : Components K L)
    (γ : Components K (terms (target I))) (a n : ℤ) :
    (L n).obj ⟶ (terms (target I) n).obj :=
  if h : a ≤ n then
    transport I L (by omega : a - 1 + ((n - a + 1).toNat : ℤ) = n)
      (iterate I K L dK dL α γ a (n - a + 1).toNat)
  else 0

end StrictLift

/-- The strict lift's ambient components, before attaching any preservation or cochain law. -/
def strictLiftAtBoundHom (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (α : K ⟶ L) (γ : K ⟶ target I) (a n : ℤ) :
    (L.X n).obj.obj ⟶ ((target I).X n).obj.obj :=
  StrictLift.component I (terms K) (terms L) (differential K) (differential L)
    (components α) (components γ) a n

namespace Cylinder

/-- The explicit cylinder term `L^n ⊕ (K^n ⊕ K^(n+1))`, with the stagewise filtration.
The last two summands form the contractible disk complex with differential `(x,y)↦(y,0)`. -/
def term (K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ) (n : ℤ) :
    DecreasingFilteredObject C :=
  DecreasingFilteredObject.binaryBiproduct (L.X n).obj
    (DecreasingFilteredObject.binaryBiproduct (K.X n).obj (K.X (n + 1)).obj)

/-- The ambient cylinder differential: `d_L` on the first summand and `(y,0)` on the disk. -/
def differential (K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ) :
    StrictLift.Differential (term K L) :=
  fun n ↦ biprod.map ((L.d n (n + 1)).hom.hom)
    ((biprod.snd : (K.X n).obj.obj ⊞ (K.X (n + 1)).obj.obj ⟶ _) ≫ biprod.inl)

/-- The ambient cylinder inclusion `(α,id,d_K)`, a split strict monomorphism termwise. -/
def inclusion {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ} (α : K ⟶ L) :
    StrictLift.Components (terms K) (term K L) :=
  fun n ↦ biprod.lift (α.f n).hom.hom (biprod.lift (𝟙 _) (K.d n (n + 1)).hom.hom)

end Cylinder

/-- The cylinder lift is computed solely on the explicit cylinder's ambient terms and
matrices. No cylinder cochain-law, quasi-isomorphism, strictness or monomorphy proof is selected. -/
def cylinderLiftHom (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (α : K ⟶ L) (γ : K ⟶ target I) (n : ℤ) :
    (Cylinder.term K L n).obj ⟶ ((target I).X n).obj.obj :=
  StrictLift.component I (terms K) (Cylinder.term K L) (differential K)
    (Cylinder.differential K L) (Cylinder.inclusion α) (components γ)
    (Classical.choose I.obj.property) n

/-- Restrict the actual cylinder lift to the original target summand. -/
def homotopyLiftHom (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (α : K ⟶ L) (γ : K ⟶ target I) (n : ℤ) :
    (L.X n).obj.obj ⟶ ((target I).X n).obj.obj :=
  biprod.inl ≫ cylinderLiftHom I α γ n

/-- The homotopy's ambient component is minus the cylinder lift on the second disk summand.
The integer equality transports its source; all other components are literal zeros. -/
def homotopyLiftHomotopyHom (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (α : K ⟶ L) (γ : K ⟶ target I) (p q : ℤ) :
    (K.X p).obj.obj ⟶ ((target I).X q).obj.obj :=
  if h : p = q + 1 then
    -(eqToHom (congrArg (fun n ↦ (K.X n).obj.obj) h) ≫ biprod.inr ≫ biprod.inr ≫
      cylinderLiftHom I α γ q)
  else 0

end FilteredInjectivePlus

end CochainComplex
