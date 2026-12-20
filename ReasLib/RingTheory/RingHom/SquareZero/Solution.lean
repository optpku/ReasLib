/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.RingTheory.Ideal.Cotangent
public import ReasLib.RingTheory.RingHom.LiftingSquare
public import ReasLib.RingTheory.RingHom.SquareZero

/-!
# Solutions of a relative square-zero algebra extension

Given a square-zero surjection π : A' →+* A, an A-algebra B, a B-module N whose
A-action is restriction of scalars along A →+* B, and an A-linear map c from
ker π to N, a solution is a square-zero surjection B' →+* B together with a
B-linear identification of its kernel with N that induces c.
-/

@[expose] public section

noncomputable section

universe u

namespace RingHom
namespace SquareZeroExtension

variable {A' A : Type u} [CommRing A'] [CommRing A]

/-- The kernel of a square-zero extension, as a type synonym of `RingHom.ker`. -/
def KernelModule (π : A' →+* A) [π.IsSquareZeroExtension] : Type u :=
  ker π

/-- The kernel module of a square-zero extension is an abelian group. -/
instance instAddCommGroup_kernelModule (π : A' →+* A) [π.IsSquareZeroExtension] :
    AddCommGroup (KernelModule π) :=
  inferInstanceAs (AddCommGroup (ker π))

/-- The kernel of a square-zero extension is a module over the source ring. -/
instance instModule_source (π : A' →+* A) [π.IsSquareZeroExtension] :
    Module A' (KernelModule π) :=
  inferInstanceAs (Module A' (ker π))

/-- The underlying element of the source ring. -/
def val {π : A' →+* A} [π.IsSquareZeroExtension] (x : KernelModule π) : A' :=
  x.1

/-- Package an element of the kernel as a kernel-module element. -/
def ofMem {π : A' →+* A} [π.IsSquareZeroExtension] {x : A'} (hx : x ∈ ker π) :
    KernelModule π :=
  ⟨x, hx⟩

/-- Canonical identification of the kernel module with the kernel ideal. -/
def equivKer (π : A' →+* A) [π.IsSquareZeroExtension] :
    KernelModule π ≃ₗ[A'] ker π :=
  LinearEquiv.refl A' (KernelModule π)

/-- The cotangent of the kernel, as a module over the target via A' ⧸ ker π ≃+* A. -/
instance instModule_cotangent (π : A' →+* A) [hπ : π.IsSquareZeroExtension] :
    Module A (Ideal.Cotangent (ker π)) :=
  Module.compHom _
    (π.quotientKerEquivOfSurjective hπ.surjective).symm.toRingHom

/-- The source-linear identification of a square-zero kernel with its cotangent module. -/
def toCotangentEquiv_source (π : A' →+* A) [hπ : π.IsSquareZeroExtension] :
    KernelModule π ≃ₗ[A'] Ideal.Cotangent (ker π) :=
  LinearEquiv.ofBijective (Ideal.toCotangent (ker π))
    ⟨fun x y hxy =>
      Subtype.ext
        (sub_eq_zero.mp
          (Iff.mp (Submodule.mem_bot A')
            (Eq.subst (motive := fun I => x.1 - y.1 ∈ I) hπ.ker_sq_eq_bot
              ((Ideal.toCotangent_eq (I := ker π) (x := x) (y := y)).mp hxy)))),
      Ideal.toCotangent_surjective (ker π)⟩

/-- The kernel of a square-zero extension is a module over the target ring. -/
instance instModule_kernelModule (π : A' →+* A) [π.IsSquareZeroExtension] :
    Module A (KernelModule π) :=
  (toCotangentEquiv_source π).toAddEquiv.module A

/-- The target-linear identification of a square-zero kernel with its cotangent module. -/
def toCotangentEquiv (π : A' →+* A) [π.IsSquareZeroExtension] :
    KernelModule π ≃ₗ[A] Ideal.Cotangent (ker π) :=
  (toCotangentEquiv_source π).toAddEquiv.linearEquiv A

variable {B : Type u} [CommRing B] [Algebra A B]

variable (π : A' →+* A) [π.IsSquareZeroExtension]

/-- The map on square-zero kernels induced by a commutative square of ring homomorphisms. -/
def kerMapOfHoms {R' R S' S : Type u} [CommRing R'] [CommRing R] [CommRing S'] [CommRing S]
    {πR : R' →+* R} [πR.IsSquareZeroExtension] {πS : S' →+* S} [πS.IsSquareZeroExtension]
    (f' : R' →+* S') (f : R →+* S) (hcomm : πS.comp f' = f.comp πR) :
    KernelModule πR →+ KernelModule πS where
  toFun x :=
    ofMem
      (Iff.mpr (mem_ker (f := πS) (r := f' x.1))
        ((DFunLike.congr_fun hcomm x.1).trans
          ((congrArg f x.2).trans (map_zero f))))
  map_zero' := by apply Subtype.ext; exact map_zero f'
  map_add' := by intro x y; apply Subtype.ext; exact map_add f' x.1 y.1

/-- `kerMapOfHoms` acts by the source map of the square. -/
theorem kerMapOfHoms_apply {R' R S' S : Type u}
    [CommRing R'] [CommRing R] [CommRing S'] [CommRing S]
    {πR : R' →+* R} [πR.IsSquareZeroExtension] {πS : S' →+* S} [πS.IsSquareZeroExtension]
    (f' : R' →+* S') (f : R →+* S) (hcomm : πS.comp f' = f.comp πR) (x : KernelModule πR) :
    val (kerMapOfHoms f' f hcomm x) = f' (val x) := rfl

/-- Compatibility alias for the externally reserved `SquareZero.Fiber` consumer.
New solution interfaces and migrated consumers use `algebraMap` directly. -/
@[deprecated "Use algebraMap A B." (since := "2026-10-22")]
abbrev structureMap : A →+* B := algebraMap A B

/-- The algebra-map specialization of the canonical square kernel map. -/
abbrev kerMapOf {Bprime : Type u} [CommRing Bprime] (fromA' : A' →+* Bprime)
    (toB : Bprime →+* B)
    (hcomm : toB.comp fromA' = (algebraMap A B).comp π)
    [toB.IsSquareZeroExtension] : KernelModule π →+ KernelModule toB :=
  kerMapOfHoms fromA' (algebraMap A B) hcomm

variable {N : Type u} [AddCommGroup N] [Module B N] [Module A N]
variable (c : KernelModule π →ₗ[A] N)

/-- A solution of the relative square-zero extension problem: a square-zero
surjection B' →+* B whose kernel is identified with N and which induces c.
The A-action on N is restriction along A →+* B. -/
structure Solution [IsScalarTower A B N] where
  /-- The unknown middle ring B'. -/
  carrier : Type u
  /-- Commutative ring structure on the middle term. -/
  [commRing : CommRing carrier]
  /-- The structure map A' →+* B'. -/
  fromA' : A' →+* carrier
  /-- The square-zero surjection B' →+* B. -/
  toB : carrier →+* B
  /-- The right-hand square commutes. -/
  comm_right : toB.comp fromA' = (algebraMap A B).comp π
  /-- The projection B' →+* B is a square-zero extension. -/
  [isSquareZero : toB.IsSquareZeroExtension]
  /-- B-linear identification of ker(B' →+* B) with N. -/
  kernelEquiv : KernelModule toB ≃ₗ[B] N
  /-- The induced map on kernels equals c. -/
  induces : ∀ x : KernelModule π,
    kernelEquiv (kerMapOf π fromA' toB comm_right x) = c x

namespace Solution

/-- Assemble a solution from a middle ring, its structure maps, a kernel
identification, and the induced-map condition. -/
def of [IsScalarTower A B N] {Bprime : Type u} [CommRing Bprime]
    (fromA' : A' →+* Bprime) (toB : Bprime →+* B)
    [hsq : toB.IsSquareZeroExtension]
    (comm_right : toB.comp fromA' = (algebraMap A B).comp π)
    (kernelEquiv : KernelModule toB ≃ₗ[B] N)
    (induces : ∀ x : KernelModule π,
      kernelEquiv (kerMapOf π fromA' toB comm_right x) = c x) :
    Solution (B := B) (N := N) π c where
  carrier := Bprime
  commRing := inferInstance
  fromA' := fromA'
  toB := toB
  comm_right := comm_right
  isSquareZero := hsq
  kernelEquiv := kernelEquiv
  induces := induces

/-- `kerMapOf` acts by the structure map A' →+* B'. -/
theorem kerMapOf_apply {Bprime : Type u} [CommRing Bprime] (fromA' : A' →+* Bprime)
    (toB : Bprime →+* B) (hcomm : toB.comp fromA' = (algebraMap A B).comp π)
    [toB.IsSquareZeroExtension] (x : KernelModule π) :
    val (kerMapOf π fromA' toB hcomm x) = fromA' (val x) := rfl

/-- The right-hand commutative square of a solution, as a lifting square. -/
def toLiftingSquare [IsScalarTower A B N] (S : Solution (B := B) (N := N) π c) :
    -- Local instance justification (proof-local temporary data): bundled `S.commRing` is not globally registered on the structure Solution.
    letI := S.commRing
    LiftingSquare π S.toB :=
  -- Local instance justification (proof-local temporary data): bundled `S.commRing` is not globally registered on the structure Solution.
  letI := S.commRing
  { upper := S.fromA'
    lower := (algebraMap A B)
    comm := S.comm_right }

end Solution

end SquareZeroExtension
end RingHom

