/- Source-type recovery for the additive Calculation declarations.
Source: optsuite/optlib@5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3.
Original statement headers and section-variable context are retained; proofs use only ReasLib.
This file is a certificate consumer, never a dependency of the public library.
-/
import ReasLib.Analysis.Calculus.Gradient.Add

noncomputable section
open Topology InnerProductSpace Set
open scoped BigOperators
namespace OptlibRecovery.CalculationAdd
variable {𝕜 F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
variable {f : F → 𝕜} {f' x : F} {L : Filter F} {s : Set F}
local notation "∇" => gradient

section Add
variable {f' : F} {g : F → 𝕜} {x : F} {g' : F}
variable {L : Filter F} {f : F → 𝕜} {L' : Filter 𝕜} {t : Set 𝕜}

-- OPTLIB-0549: original source type.
theorem HasGradientAtFilter.add (hf : HasGradientAtFilter f f' x L)
    (hg : HasGradientAtFilter g g' x L) :
    HasGradientAtFilter (fun y => f y + g y) (f' + g') x L := by
  exact _root_.HasGradientAtFilter.add hf hg

-- OPTLIB-0550: original source type.
theorem HasGradientWithinAt.add (hf : HasGradientWithinAt f f' s x)
    (hg : HasGradientWithinAt g g' s x) :
    HasGradientWithinAt (fun y => f y + g y) (f' + g') s x := by
  exact _root_.HasGradientWithinAt.add hf hg

-- OPTLIB-0551: original source type.
theorem HasGradientAt.add (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun x => f x + g x) (f' + g') x := by
  exact _root_.HasGradientAt.add hf hg

-- OPTLIB-0552: original source type.
theorem gradient_add (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    ∇ (fun y => f y + g y) x = ∇ f x + ∇ g x := by
  exact _root_.gradient_add hf hg

-- OPTLIB-0553: original source type.
theorem HasGradientAtFilter.add_const (hf : HasGradientAtFilter f f' x L) (c : 𝕜) :
    HasGradientAtFilter (fun y => f y + c) f' x L := by
  exact _root_.HasGradientAtFilter.add_const hf c

-- OPTLIB-0554: original source type.
theorem HasGradientWithinAt.add_const (hf : HasGradientWithinAt f f' s x) (c : 𝕜) :
    HasGradientWithinAt (fun y => f y + c) f' s x := by
  exact _root_.HasGradientWithinAt.add_const hf c

-- OPTLIB-0555: original source type.
theorem HasGradientAt.add_const (hf : HasGradientAt f f' x) (c : 𝕜) :
    HasGradientAt (fun x => f x + c) f' x := by
  exact _root_.HasGradientAt.add_const hf c

-- OPTLIB-0556: original source type.
theorem gradient_add_const (c : 𝕜) : ∇ (fun y => f y + c) x = ∇ f x := by
  exact _root_.gradient_add_const c

-- OPTLIB-0557: original source type.
theorem HasGradientAtFilter.const_add (hf : HasGradientAtFilter f f' x L) (c : 𝕜) :
    HasGradientAtFilter (fun y => c + f y) f' x L := by
  exact _root_.HasGradientAtFilter.const_add hf c

-- OPTLIB-0558: original source type.
theorem HasGradientWithinAt.const_add (hf : HasGradientWithinAt f f' s x) (c : 𝕜) :
    HasGradientWithinAt (fun y => c + f y) f' s x := by
  exact _root_.HasGradientWithinAt.const_add hf c

-- OPTLIB-0559: original source type.
theorem HasGradientAt.const_add (hf : HasGradientAt f f' x) (c : 𝕜) :
    HasGradientAt (fun x => c + f x) f' x := by
  exact _root_.HasGradientAt.const_add hf c

-- OPTLIB-0560: original source type.
theorem Gradient_const_add (c : 𝕜) : ∇ (fun y => c + f y) x = ∇ f x := by
  exact _root_.gradient_const_add c

end Add

section Sum
variable {ι : Type*} {u : Finset ι} {A : ι → F → 𝕜} {A' : ι → F}

-- OPTLIB-0561: original source type.
theorem HasGradientAtFilter.sum (h : ∀ i ∈ u, HasGradientAtFilter (A i) (A' i) x L) :
    HasGradientAtFilter (fun y => ∑ i ∈ u, A i y) (∑ i ∈ u, A' i) x L := by
  exact _root_.HasGradientAtFilter.sum h

-- OPTLIB-0562: original source type.
theorem HasGradientWithinAt.sum (h : ∀ i ∈ u, HasGradientWithinAt (A i) (A' i) s x) :
    HasGradientWithinAt (fun y => ∑ i ∈ u, A i y) (∑ i ∈ u, A' i) s x := by
  exact _root_.HasGradientWithinAt.sum h

-- OPTLIB-0563: original source type.
theorem HasGradientAt.sum (h : ∀ i ∈ u, HasGradientAt (A i) (A' i) x) :
    HasGradientAt (fun y => ∑ i ∈ u, A i y) (∑ i ∈ u, A' i) x := by
  exact _root_.HasGradientAt.sum h

-- OPTLIB-0564: original source type.
theorem gradient_sum (h : ∀ i ∈ u, DifferentiableAt 𝕜 (A i) x) :
    ∇ (fun y => ∑ i ∈ u, A i y) x = ∑ i ∈ u, ∇ (A i) x := by
  exact _root_.gradient_sum h

end Sum

section Neg

-- OPTLIB-0565: original source type.
theorem HasGradientAtFilter.neg (h : HasGradientAtFilter f f' x L) :
    HasGradientAtFilter (fun x => -f x) (-f') x L := by
  exact _root_.HasGradientAtFilter.neg h

-- OPTLIB-0566: original source type.
theorem HasGradientWithinAt.neg (h : HasGradientWithinAt f f' s x) :
    HasGradientWithinAt (fun x => -f x) (-f') s x := by
  exact _root_.HasGradientWithinAt.neg h

-- OPTLIB-0567: original source type.
theorem HasGradientAt.neg (h : HasGradientAt f f' x) :
    HasGradientAt (fun x => -f x) (-f') x := by
  exact _root_.HasGradientAt.neg h

-- OPTLIB-0568: original source type.
theorem gradient_neg : ∇ (fun y => - f y) x = - ∇ f x := by
  exact _root_.gradient_neg 

end Neg

section Sub
variable {f' : F} {g : F → 𝕜} {x : F} {g' : F}
variable {L : Filter F} {f : F → 𝕜} {L' : Filter 𝕜} {t : Set 𝕜}

-- OPTLIB-0569: original source type.
theorem HasGradientAtFilter.sub (hf : HasGradientAtFilter f f' x L)
    (hg : HasGradientAtFilter g g' x L) :
    HasGradientAtFilter (fun x => f x - g x) (f' - g') x L := by
  exact _root_.HasGradientAtFilter.sub hf hg

-- OPTLIB-0570: original source type.
theorem HasGradientWithinAt.sub (hf : HasGradientWithinAt f f' s x)
    (hg : HasGradientWithinAt g g' s x) :
    HasGradientWithinAt (fun x => f x - g x) (f' - g') s x := by
  exact _root_.HasGradientWithinAt.sub hf hg

-- OPTLIB-0571: original source type.
theorem HasGradientAt.sub (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun x => f x - g x) (f' - g') x := by
  exact _root_.HasGradientAt.sub hf hg

-- OPTLIB-0572: original source type.
theorem gradient_sub (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    ∇ (fun y => f y - g y) x = ∇ f x - ∇ g x := by
  exact _root_.gradient_sub hf hg

-- OPTLIB-0573: original source type.
theorem HasGradientAtFilter.sub_const (hf : HasGradientAtFilter f f' x L) (c : 𝕜) :
    HasGradientAtFilter (fun x => f x - c) f' x L := by
  exact _root_.HasGradientAtFilter.sub_const hf c

-- OPTLIB-0574: original source type.
theorem HasGradientWithinAt.sub_const (hf : HasGradientWithinAt f f' s x) (c : 𝕜) :
    HasGradientWithinAt (fun x => f x - c) f' s x := by
  exact _root_.HasGradientWithinAt.sub_const hf c

-- OPTLIB-0575: original source type.
theorem HasGradientAt.sub_const (hf : HasGradientAt f f' x) (c : 𝕜) :
    HasGradientAt (fun x => f x - c) f' x := by
  exact _root_.HasGradientAt.sub_const hf c

-- OPTLIB-0576: original source type.
theorem Gradient_sub_const (c : 𝕜) : ∇ (fun y => f y - c) x = ∇ f x := by
  exact _root_.gradient_sub_const c

-- OPTLIB-0577: original source type.
theorem HasGradientAtFilter.const_sub (hf : HasGradientAtFilter f f' x L) (c : 𝕜) :
    HasGradientAtFilter (fun x => c - f x) (-f') x L := by
  exact _root_.HasGradientAtFilter.const_sub hf c

-- OPTLIB-0578: original source type.
theorem HasGradientWithinAt.const_sub (hf : HasGradientWithinAt f f' s x) (c : 𝕜) :
    HasGradientWithinAt (fun x => c - f x) (-f') s x := by
  exact _root_.HasGradientWithinAt.const_sub hf c

-- OPTLIB-0579: original source type.
theorem HasGradientAt.const_sub (hf : HasGradientAt f f' x) (c : 𝕜) :
    HasGradientAt (fun x => c - f x) (-f') x := by
  exact _root_.HasGradientAt.const_sub hf c

-- OPTLIB-0580: original source type.
theorem gradient_const_sub (c : 𝕜) : ∇ (fun y => c - f y) x = - ∇ f x := by
  exact _root_.gradient_const_sub c

end Sub

end OptlibRecovery.CalculationAdd
