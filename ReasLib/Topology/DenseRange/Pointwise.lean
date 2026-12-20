/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.Constructions.SumProd

/-! Pointwise extension of identities from dense sets and their products. -/

set_option autoImplicit false

public section

/-- Two continuous maps to a Hausdorff space that agree on a dense image agree everywhere. -/
lemma DenseRange.eq {X Y ι} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {e : ι → X}
    (D : DenseRange e) {f g : X → Y} (h : ∀ a, f (e a) = g (e a) := by aesop)
    (a : Continuous f := by fun_prop) (b : Continuous g := by fun_prop) x : f x = g x :=
  congrFun (D.equalizer a b (funext h)) x

/-- Extend an identity in two variables from independent dense families. -/
lemma DenseRange.eq₂ {X Y Z ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z] {e : ι → X} {d : κ → Y}
    (he : DenseRange e) (hd : DenseRange d) {f g : X → Y → Z}
    (h : ∀ i j, f (e i) (d j) = g (e i) (d j))
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (x : X) (y : Y) : f x y = g x y :=
  (he.prodMap hd).eq (f := Function.uncurry f) (g := Function.uncurry g)
    (fun p => h p.1 p.2) hf hg (x, y)
