import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.LinearAlgebra.Quotient.Basic

namespace NzLean.Foundations.SmoothQuotientDescent

noncomputable section

open Set
open scoped ContDiff Manifold

/- Li–Sheng, arXiv:2602.13838v3, §2, around line 434, on Dolbeault
   operators and almost complex structures. This is the smooth descent
   step for a morphism that vanishes on a subbundle. The bundles are
   presented by linear atlases on a common open cover. The adapted frames
   identify C with the second factor. The first factor gives quotient
   coordinates, and insertion with zero second coordinate gives the
   local right inverse in the proof. -/

structure OpenCover (M J : Type*) [TopologicalSpace M] where
  dom : J → Set M
  isOpen_dom : ∀ i, IsOpen (dom i)
  covers : ∀ x : M, ∃ i, x ∈ dom i

abbrev CoordinateFiber (r : ℕ) := Fin r → ℂ

section LinearQuotient

variable {E V K : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup K] [Module ℂ K]

private def quotientFrame (C : Submodule ℂ E) (e : E ≃ₗ[ℂ] V × K)
    (h : ∀ w, w ∈ C ↔ (e w).1 = 0) : (E ⧸ C) ≃ₗ[ℂ] V := by
  let L : (E ⧸ C) →ₗ[ℂ] V :=
    C.liftQ ((LinearMap.fst ℂ V K).comp e.toLinearMap) (fun w hw => (h w).mp hw)
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro q hq
    obtain ⟨w, rfl⟩ := C.mkQ_surjective q
    change (e w).1 = 0 at hq
    exact (Submodule.Quotient.mk_eq_zero C).mpr ((h w).mpr hq)
  · intro v
    refine ⟨C.mkQ (e.symm (v, 0)), ?_⟩
    change (e (e.symm (v, 0))).1 = v
    rw [e.apply_symm_apply]

private theorem quotientFrame_mk (C : Submodule ℂ E) (e : E ≃ₗ[ℂ] V × K)
    (h : ∀ w, w ∈ C ↔ (e w).1 = 0) (w : E) :
    quotientFrame C e h (C.mkQ w) = (e w).1 := rfl

private theorem quotientFrame_symm_mk (C : Submodule ℂ E) (e : E ≃ₗ[ℂ] V × K)
    (h : ∀ w, w ∈ C ↔ (e w).1 = 0) (v : V) :
    (quotientFrame C e h).symm v = C.mkQ (e.symm (v, 0)) := by
  apply (quotientFrame C e h).injective
  rw [LinearEquiv.apply_symm_apply, quotientFrame_mk, e.apply_symm_apply]

end LinearQuotient

section Atlases

variable (D : Type*) {M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M]

private def chartDomain (U : Set M) (p : M) (V : Type*) : Set (D × V) :=
  {z | z.1 ∈ (chartAt D p).target ∧ (chartAt D p).symm z.1 ∈ U}

private def chartFunction {U : Set M} {V W : Type*} [Zero W]
    (f : U → V → W) (p : M) (z : D × V) : W := by
  classical
  exact if hz : (chartAt D p).symm z.1 ∈ U then
    f ⟨(chartAt D p).symm z.1, hz⟩ z.2
  else 0

/-- Joint smoothness in real base and fiber coordinates on the given domain. -/
def CoordinatesSmooth {U : Set M} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : U → V → W) : Prop :=
  ∀ p : M, ContDiffOn ℝ ∞ (chartFunction D f p) (chartDomain D U p V)

private theorem coordinatesSmooth_congr {U : Set M} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : U → V → W}
    (hf : CoordinatesSmooth D f) (h : ∀ x v, f x v = g x v) :
    CoordinatesSmooth D g := by
  have hfg : f = g := funext fun x => funext (h x)
  rw [← hfg]
  exact hf

private theorem smoothInsert {V K : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup K] [NormedSpace ℝ K] :
    ContDiff ℝ ∞ (fun v : V => (v, (0 : K))) :=
  contDiff_id.prodMk contDiff_const

private theorem coordinatesSmooth_pre_post {U : Set M} {V W V' W' : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {f : U → V → W} {g : V' → V} {k : W → W'}
    (hf : CoordinatesSmooth D f) (hg : ContDiff ℝ ∞ g)
    (hk : ContDiff ℝ ∞ k) :
    CoordinatesSmooth D (fun x v => k (f x (g v))) := by
  intro p
  let F : D × V' → D × V := fun z => (z.1, g z.2)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk (hg.comp contDiff_snd)
  have hmap : Set.MapsTo F (chartDomain D U p V') (chartDomain D U p V) := by
    intro z hz
    exact hz
  have hcomp := (hf p).comp hF.contDiffOn hmap
  have hk' : ContDiffOn ℝ ∞ k (Set.univ : Set W) := hk.contDiffOn
  have htotal := hk'.comp hcomp (by
    intro z hz
    exact Set.mem_univ _)
  refine htotal.congr ?_
  intro z hz
  have hzU : (chartAt D p).symm z.1 ∈ U := hz.2
  simp [chartFunction, F, hzU]

/-- Linear trivializations with smooth changes of fiber coordinates. -/
structure BundleAtlas {J : Type*} (U : OpenCover M J)
    (A : M → Type*) [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [Module ℂ V] where
  frame : ∀ i, (x : U.dom i) → A x.val ≃ₗ[ℂ] V
  smoothChange : ∀ i j, CoordinatesSmooth D (U := U.dom i ∩ U.dom j)
    (fun x (v : V) =>
      frame j ⟨x.val, x.property.2⟩ ((frame i ⟨x.val, x.property.1⟩).symm v))

variable {J : Type*} {U : OpenCover M J}
  {A B : M → Type*} [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]

/-- The coordinate criterion for a smooth complex bundle morphism over the identity. -/
def BundleAtlas.IsSmooth {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Module ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Module ℂ W]
    (FA : BundleAtlas D U A V) (FB : BundleAtlas D U B W)
    (a : ∀ x, A x →ₗ[ℂ] B x) : Prop :=
  ∀ i, CoordinatesSmooth D (U := U.dom i)
    (fun x (v : V) => FB.frame i x (a x.val ((FA.frame i x).symm v)))

variable {q c b : ℕ}

/-- The quotient atlas induced by frames in which C is the second factor. -/
def quotientAtlas
    (FA : BundleAtlas D U A (CoordinateFiber q × CoordinateFiber c))
    (C : ∀ x, Submodule ℂ (A x))
    (hC : ∀ i (x : U.dom i) (w : A x.val), w ∈ C x.val ↔ (FA.frame i x w).1 = 0) :
    BundleAtlas D U (fun x => A x ⧸ C x) (CoordinateFiber q) where
  frame i x := quotientFrame (C x.val) (FA.frame i x) (hC i x)
  smoothChange i j := by
    refine coordinatesSmooth_congr D
      (coordinatesSmooth_pre_post D
        (g := fun v : CoordinateFiber q => (v, (0 : CoordinateFiber c)))
        (k := fun w : CoordinateFiber q × CoordinateFiber c => w.1)
        (FA.smoothChange i j) smoothInsert contDiff_fst) ?_
    intro x v
    simp only [quotientFrame_symm_mk, quotientFrame_mk]

/-- A smooth morphism that annihilates C descends uniquely to A/C.
The adapted frames encode smoothness of the subbundle inclusion. -/
theorem smoothQuotientDescent [IsManifold (𝓘(ℝ, D)) ∞ M]
    (FA : BundleAtlas D U A (CoordinateFiber q × CoordinateFiber c))
    (FB : BundleAtlas D U B (CoordinateFiber b))
    (C : ∀ x, Submodule ℂ (A x))
    (hC : ∀ i (x : U.dom i) (w : A x.val), w ∈ C x.val ↔ (FA.frame i x w).1 = 0)
    (a : ∀ x, A x →ₗ[ℂ] B x) (ha : BundleAtlas.IsSmooth D FA FB a)
    (hzero : ∀ x (w : A x), w ∈ C x → a x w = 0) :
    ∃! d : (x : M) → (A x ⧸ C x) →ₗ[ℂ] B x,
      BundleAtlas.IsSmooth D (quotientAtlas D FA C hC) FB d ∧
        ∀ x (w : A x), d x ((C x).mkQ w) = a x w := by
  let d : (x : M) → (A x ⧸ C x) →ₗ[ℂ] B x :=
    fun x => (C x).liftQ (a x) (hzero x)
  have hfit : ∀ x (w : A x), d x ((C x).mkQ w) = a x w := fun _ _ => rfl
  refine ⟨d, ⟨?_, hfit⟩, ?_⟩
  · intro i
    change CoordinatesSmooth D (U := U.dom i) (fun x (v : CoordinateFiber q) =>
      FB.frame i x (d x.val ((quotientFrame (C x.val) (FA.frame i x) (hC i x)).symm v)))
    refine coordinatesSmooth_congr D
      (coordinatesSmooth_pre_post D
        (g := fun v : CoordinateFiber q => (v, (0 : CoordinateFiber c)))
        (k := fun w : CoordinateFiber b => w)
        (ha i) smoothInsert contDiff_id) ?_
    intro x v
    simp only [quotientFrame_symm_mk, hfit]
  · intro d' hd'
    funext x
    apply LinearMap.ext
    intro y
    obtain ⟨w, rfl⟩ := (C x).mkQ_surjective y
    exact (hd'.2 x w).trans (hfit x w).symm

end Atlases

end

end NzLean.Foundations.SmoothQuotientDescent
