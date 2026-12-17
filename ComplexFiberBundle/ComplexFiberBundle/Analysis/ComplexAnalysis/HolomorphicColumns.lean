import ComplexFiberBundle.Geometry.AdaptedFrames.AdaptedPresentation
import Mathlib.LinearAlgebra.Contraction

/-! # Holomorphic evaluation and rank-one bundle maps -/

noncomputable section
open CategoryTheory TopologicalSpace
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.HolomorphicFrames

universe u
variable {X : TopCat.{u}} {ι : Type*} {F G : X → Type u}
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
  {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {C : CoverDolbeault.OpenCover X ι}

variable (A : Frames C F V) (B : Frames C G W) [FiniteDimensional ℂ W]

def dualFrames : Frames C (fun x => Module.Dual ℂ (G x)) (W →L[ℂ] ℂ) where
  coord i x := ((B.coord i x).arrowCongr (LinearEquiv.refl ℂ ℂ)).trans
    LinearMap.toContinuousLinearMap

@[simp] theorem dualFrames_apply (i : ι) (x : C.U i) (q : Module.Dual ℂ (G x.val)) (w : W) :
    (dualFrames B).coord i x q w = q ((B.coord i x).symm w) := rfl

theorem regular_eval {O : Opens X} {a : (x : O) → G x.val →ₗ[ℂ] F x.val}
    {b : (x : O) → G x.val} (ha : Regular (E := E) (homFrames B A) a)
    (hb : Regular (E := E) B b) : Regular (E := E) A (fun x => a x (b x)) := by
  intro x i hx
  obtain ⟨g, hg, D, hD, hDU, hDi, eqg⟩ := ha x i hx
  obtain ⟨k, hk, K, hK, hKU, hKi, eqk⟩ := hb x i hx
  refine ⟨fun y => g y (k y), ?_, D ⊓ K, ⟨hD, hK⟩, inf_le_left.trans hDU,
    inf_le_left.trans hDi, ?_⟩
  · have hp := (mdifferentiableAt_prod_module_iff (fun y => (g y, k y))).2 ⟨hg, hk⟩
    have hd : DifferentiableAt ℂ (fun p : (W →L[ℂ] V) × W => p.1 p.2) (g x.val, k x.val) :=
      differentiableAt_fst.clm_apply differentiableAt_snd
    exact (mdifferentiableAt_iff_differentiableAt.mpr hd).comp x.val hp
  · intro y
    have eg := eqg ⟨y.val, y.property.1⟩
    have ek := eqk ⟨y.val, y.property.2⟩
    dsimp only at eg ek ⊢
    rw [eg, ek]
    simp

theorem regular_rankOne {O : Opens X} {q : (x : O) → Module.Dual ℂ (G x.val)}
    {a : (x : O) → F x.val} (hq : Regular (E := E) (dualFrames B) q)
    (ha : Regular (E := E) A a) :
    Regular (E := E) (homFrames B A) (fun x => (q x).smulRight (a x)) := by
  intro x i hx
  obtain ⟨g, hg, D, hD, hDU, hDi, eqg⟩ := hq x i hx
  obtain ⟨k, hk, K, hK, hKU, hKi, eqk⟩ := ha x i hx
  refine ⟨fun y => (g y).smulRight (k y), ?_, D ⊓ K, ⟨hD, hK⟩, inf_le_left.trans hDU,
    inf_le_left.trans hDi, ?_⟩
  · have hp := (mdifferentiableAt_prod_module_iff (fun y => (g y, k y))).2 ⟨hg, hk⟩
    have hd : DifferentiableAt ℂ (fun p : (W →L[ℂ] ℂ) × V => p.1.smulRight p.2)
        (g x.val, k x.val) := (ContinuousLinearMap.smulRightL ℂ W V).isBoundedBilinearMap.differentiableAt _
    exact (mdifferentiableAt_iff_differentiableAt.mpr hd).comp x.val hp
  · intro y
    have eg := eqg ⟨y.val, y.property.1⟩
    have ek := eqk ⟨y.val, y.property.2⟩
    dsimp only at eg ek ⊢
    rw [eg, ek]
    ext w
    simp

end NonlinearHodge.PaperGeometry.HolomorphicFrames
