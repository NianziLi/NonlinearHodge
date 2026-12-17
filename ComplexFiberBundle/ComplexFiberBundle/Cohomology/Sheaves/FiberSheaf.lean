import ComplexFiberBundle.Geometry.ComplexBundles.FiberCharts
import ComplexFiberBundle.Cohomology.Sheaves.TangentSheaves

/-! # Holomorphic sections tested in the adapted charts of a fiber -/

noncomputable section

open TopologicalSpace CategoryTheory

namespace NonlinearHodge.PaperGeometry.FiberSheaf

universe u
variable {X : TopCat.{u}} {V W ι : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : X → Type u} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]

/-- Coordinates on a vector bundle over the open chart domains. -/
structure Frames (F : X → Type u) [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    (V W ι : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] where
  chart : ι → OpenPartialHomeomorph X V
  frame : (i : ι) → (x : (chart i).source) → F x.val ≃ₗ[ℂ] W

namespace Frames

variable (A : Frames F V W ι)

/-- On the intersection with a chart, the matrix of a section has a
complex-differentiable germ. -/
def Regular {O : Opens X} (s : (x : O) → F x.val) : Prop :=
  ∀ (x : O) (i : ι), x.val ∈ (A.chart i).source →
    ∃ (g : V → W), DifferentiableAt ℂ g (A.chart i x.val) ∧
      ∃ (D : Opens X) (_ : x.val ∈ D) (l : D ≤ O)
        (j : (D : Set X) ⊆ (A.chart i).source),
        ∀ y : D, g (A.chart i y.val) = A.frame i ⟨y.val, j y.property⟩ (s ⟨y.val, l y.property⟩)

def regularSections : TangentSheaves.RegularSections F where
  pred := Regular A
  res incl s hs := by
    intro x i hx
    obtain ⟨g, hg, D, hd, l, j, eg⟩ := hs (incl x) i hx
    refine ⟨g, hg, D ⊓ _, ⟨hd, x.property⟩, inf_le_right, fun _ hy => j hy.1, ?_⟩
    intro y
    exact eg ⟨y.val, y.property.1⟩
  locality s hs := by
    intro x i hx
    obtain ⟨D, hD, incl, hr⟩ := hs x
    obtain ⟨g, hg, R, hR, l, j, eg⟩ := hr ⟨x.val, hD⟩ i hx
    exact ⟨g, hg, R, hR, l.trans incl.le, j, eg⟩
  zero_mem O := by
    intro x i hx
    let D : Opens X := ⟨(A.chart i).source, (A.chart i).open_source⟩
    refine ⟨0, differentiableAt_const _, D ⊓ O, ⟨hx, x.property⟩,
      inf_le_right, (fun _ h => h.1), ?_⟩
    intro y
    exact (map_zero _).symm
  add_mem := by
    intro O s t hs ht x i hx
    obtain ⟨g, hg, D, hd, l, j, eg⟩ := hs x i hx
    obtain ⟨k, hk, R, hR, m, _, ek⟩ := ht x i hx
    refine ⟨g + k, hg.add hk, D ⊓ R, ⟨hd, hR⟩, inf_le_left.trans l,
      (fun _ h => j h.1), ?_⟩
    intro y
    change g (A.chart i y.val) + k (A.chart i y.val) = _
    rw [eg ⟨y.val, y.property.1⟩, ek ⟨y.val, y.property.2⟩]
    exact (map_add _ _ _).symm
  neg_mem := by
    intro O s hs x i hx
    obtain ⟨g, hg, D, hd, l, j, eg⟩ := hs x i hx
    refine ⟨-g, hg.neg, D, hd, l, j, ?_⟩
    intro y
    change -g (A.chart i y.val) = _
    rw [eg y]
    exact (map_neg _ _).symm

variable {G : X → Type u} [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  (B : Frames G V Z ι)

/-- A bundle morphism acting by a constant matrix in each local coordinate
pair preserves the fiberwise holomorphic section predicates. -/
theorem regular_map (p : (x : X) → F x →ₗ[ℂ] G x) (hchart : A.chart = B.chart)
    (matrix : ι → W →L[ℂ] Z)
    (commutes : ∀ i (x : (A.chart i).source) (v : F x.val),
      B.frame i ⟨x.val, congrArg (fun e : OpenPartialHomeomorph X V => e.source) (congrFun hchart i) ▸ x.property⟩
        (p x.val v) = matrix i (A.frame i x v))
    {O : Opens X} {s : (x : O) → F x.val} (h : A.Regular s) :
    B.Regular (fun x => p x.val (s x)) := by
  intro x i hx
  have he := congrFun hchart i
  have hx' : x.val ∈ (A.chart i).source := (congrArg (fun e : OpenPartialHomeomorph X V => e.source) he).symm ▸ hx
  obtain ⟨g, hg, D, hd, l, j, eq⟩ := h x i hx'
  have hdif : DifferentiableAt ℂ (matrix i ∘ g) (A.chart i x.val) :=
    (matrix i).differentiableAt.comp _ hg
  refine ⟨matrix i ∘ g, he ▸ hdif, D, hd, l,
    fun _ hy => congrArg (fun e : OpenPartialHomeomorph X V => e.source) he ▸ j hy, ?_⟩
  intro y
  have hval := congrArg (fun e : OpenPartialHomeomorph X V => e y.val) he
  change A.chart i y.val = B.chart i y.val at hval
  rw [Function.comp_apply, ← hval, eq y]
  exact (commutes i ⟨y.val, j y.property⟩ _).symm

end Frames
end NonlinearHodge.PaperGeometry.FiberSheaf
