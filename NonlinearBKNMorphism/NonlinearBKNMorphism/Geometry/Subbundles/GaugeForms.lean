import NonlinearBKNMorphism.Geometry.Subbundles.LineStokes
import NonlinearBKNMorphism.Geometry.Subbundles.UnitaryChange
import Mathlib.Analysis.Matrix.Normed

/-!
# Adapted unitary data on a complex manifold

The equations and differentiability are tested in real base coordinates.
They involve the actual exterior derivatives of the local forms. On a
gauge overlap only the algebraic parts of the change of frame laws are
needed. The pointwise choice of a preferred gauge is arbitrary.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Adapted

open Complex Matrix Bochner MetricTensor MeasureTheory Coupling.Global Graphs.Hamiltonian Filter
open scoped Matrix Matrix.Norms.Elementwise Manifold Topology ContDiff

section Forms

variable {B S E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local expression of a vector-valued one-form. -/
def localForm (f : S → B →L[ℝ] E) (c : OpenPartialHomeomorph S B) (y : B) :=
  (f (c.symm y)).comp (D B B c.symm y)

def exterior (f : S → B →L[ℝ] E) (c : OpenPartialHomeomorph S B) (y v w : B) :=
  fderiv ℝ (localForm f c) y v w - fderiv ℝ (localForm f c) y w v

def RegularAt (f : S → B →L[ℝ] E) (s : S) : Prop :=
  ∀ (c : OpenPartialHomeomorph S B),
    ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm c.target →
    ∀ y ∈ c.target, c.symm y = s → ContDiffAt ℝ 1 (localForm f c) y

theorem RegularAt.continuous [IsManifold 𝓘(ℝ,B) ∞ S] {f : S → B →L[ℝ] E} {s : S}
    (h : RegularAt f s) (p : S → B)
    (hp : ContinuousAt (fun t => (⟨t,p t⟩ : TangentBundle 𝓘(ℝ,B) S)) s) :
    ContinuousAt (fun t => f t (p t)) s := by
  let c := chartAt B s
  have hs : s ∈ c.source := mem_chart_source _ _
  have ci : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm c.target := contMDiffOn_chart_symm
  have cf : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) 1 c c.source := contMDiffOn_chart
  have ct := cf.contMDiffAt (c.open_source.mem_nhds hs)
  have hv : ContinuousAt (fun t => D B B c t (p t)) s := by
    have k := (ct.continuousAt_tangentMap (x₀ := ⟨s,p s⟩) le_rfl).comp
      (f := fun t => (⟨t,p t⟩ : TangentBundle 𝓘(ℝ,B) S)) hp
    simpa only [trivializationAt_model_space_apply] using!
      ((FiberBundle.continuousAt_totalSpace B _).mp k).2
  have hc := (h c ci (c s) (c.map_source hs) (c.left_inv hs)).continuousAt
  apply ((hc.comp ct.continuousAt).clm_apply hv).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hs] with t ht
  have he : c.symm ∘ c =ᶠ[𝓝 t] id :=
    (c.open_source.eventually_mem ht).mono fun _ hy => c.left_inv hy
  have e := he.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
  rw [mfderiv_comp t ((ci.contMDiffAt
    (c.open_target.mem_nhds (c.map_source ht))).mdifferentiableAt (by simp))
    ((cf.contMDiffAt (c.open_source.mem_nhds ht)).mdifferentiableAt one_ne_zero),
    mfderiv_id] at e
  have iv : D B B c.symm (c t) (D B B c t (p t)) = p t := DFunLike.congr_fun e (p t)
  change f t (p t) = f (c.symm (c t)) (D B B c.symm (c t) (D B B c t (p t)))
  rw [c.left_inv ht, iv]

theorem scalar_exterior (f : S → B →L[ℝ] E) (L : E →L[ℝ] ℝ)
    (η : S → B →L[ℝ] ℝ) (c : OpenPartialHomeomorph S B) (y : B)
    (hf : ContDiffAt ℝ 1 (localForm f c) y)
    (he : ∀ᶠ z in 𝓝 y, η (c.symm z) = L.comp (f (c.symm z))) :
    ContDiffAt ℝ 1 (pullOne η c) y ∧ ∀ v w : B,
      fderiv ℝ (pullOne η c) y v w - fderiv ℝ (pullOne η c) y w v =
        L (exterior f c y v w) := by
  let P := ContinuousLinearMap.compL ℝ B E ℝ L
  have e : pullOne η c =ᶠ[𝓝 y] P ∘ localForm f c := by
    filter_upwards [he] with z hz
    unfold pullOne
    rw [hz]
    rfl
  refine ⟨(P.contDiff.contDiffAt.comp y hf).congr_of_eventuallyEq e, fun v w => ?_⟩
  rw [e.fderiv_eq, fderiv_comp y P.differentiableAt (hf.differentiableAt one_ne_zero),
    P.fderiv, exterior, map_sub]
  rfl

end Forms

variable {U V : Type*} [Fintype U] [Fintype V]

def traceIm : Mat U V →L[ℝ] ℝ :=
  (show Mat U V →ₗ[ℝ] ℝ from {
    toFun := fun t => t.toBlocks₁₁.trace.im
    map_add' := fun x y => by
      change (x.toBlocks₁₁ + y.toBlocks₁₁).trace.im = _
      rw [trace_add, add_im]
    map_smul' := fun r x => by
      change (r • x.toBlocks₁₁).trace.im = r • _
      rw [trace_smul, Complex.real_smul, mul_im, ofReal_im, ofReal_re, zero_mul, add_zero]
      rfl }).toContinuousLinearMap

def realConnection : Mat U V →L[ℝ] Mat U V :=
  (show Mat U V →ₗ[ℝ] Mat U V from {
    toFun := skew
    map_add' := fun x y => by simp only [skew,conjTranspose_add]; abel
    map_smul' := fun r x => by simp [skew,conjTranspose_smul,smul_sub] }).toContinuousLinearMap

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [DecidableEq U] [DecidableEq V]

abbrev Form (B U V : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype U] [Fintype V] :=
  B →L[ℂ] Mat U V

/-- Local coefficients in a covering by gauges adapted to the same
orthogonal splitting. The (1,0) part of the unitary connection is A. -/
structure Gauges (B S U V : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] where
  index : Type*
  patch : index → Set S
  isOpen : ∀ i, IsOpen (patch i)
  cover : ∀ s, ∃ i, s ∈ patch i
  A : index → S → Form B U V
  T : index → S → Form B U V
  smoothA : ∀ i s, s ∈ patch i → RegularAt (fun x => (A i x).restrictScalars ℝ) s
  smoothT : ∀ i s, s ∈ patch i → RegularAt (fun x => (T i x).restrictScalars ℝ) s
  change : ∀ i j s, s ∈ patch i → s ∈ patch j → ∀ v,
    Change (A i s v) (T i s v) (A j s v) (T j s v)

namespace Gauges
variable (H : Gauges B S U V)

def atPoint (s : S) := (H.cover s).choose
theorem mem (s : S) : s ∈ H.patch (H.atPoint s) := (H.cover s).choose_spec

def slice (s : S) (v : B) := pair (H.A (H.atPoint s) s v) (H.T (H.atPoint s) s v)

def Higgs : Prop := ∀ i s, s ∈ H.patch i → ∀ v, (pair (H.A i s v) (H.T i s v)).Higgs
def Flat : Prop := ∀ i s, s ∈ H.patch i → ∀ v, (pair (H.A i s v) (H.T i s v)).Flat

def connection (i : H.index) (s : S) : B →L[ℝ] Mat U V :=
  realConnection.comp ((H.A i s).restrictScalars ℝ)

def field (i : H.index) (s : S) : B →L[ℝ] Mat U V := (H.T i s).restrictScalars ℝ

def η (s : S) : B →L[ℝ] ℝ := traceIm.comp (H.field (H.atPoint s) s)

theorem eta_eq (i : H.index) (s : S) (h : s ∈ H.patch i) :
    H.η s = traceIm.comp (H.field i s) := by
  ext v
  exact congrArg Complex.im (H.change i (H.atPoint s) s h (H.mem s) v).invariants.2.2

/-- The Hitchin and holomorphic-field equations, tested on real complex
lines. Both derivatives are computed from the gauge coefficients. -/
structure Harmonic : Prop where
  hitchin : ∀ i s, s ∈ H.patch i → ∀ v,
    Hitchin (H.A i s v) (H.T i s v)
      (exterior (H.connection i) (chartAt B s) (chartAt B s s) v (I • v))
  holomorphic : ∀ i (c : OpenPartialHomeomorph S B),
    ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm c.target →
    ∀ y ∈ c.target, c.symm y ∈ H.patch i → ∀ v w : B,
      D B B c.symm y w = I • D B B c.symm y v →
      HolomorphicField (H.A i (c.symm y) (D B B c.symm y v))
        (H.T i (c.symm y) (D B B c.symm y v)) (exterior (H.field i) c y v w)

theorem lineTrace (hh : H.Harmonic) (hf : H.Flat) :
    LineTrace H.η (fun s v => -2 * (H.slice s v).secondDefect) := by
  intro c hc y hy
  let i := H.atPoint (c.symm y)
  have hi : c.symm y ∈ H.patch i := H.mem _
  have hs := H.smoothT i _ hi c hc y hy rfl
  have he := scalar_exterior (H.field i) traceIm H.η c y hs
    ((c.continuousAt_symm hy).eventually ((H.isOpen i).eventually_mem hi) |>.mono
      fun _ h => H.eta_eq i _ h)
  refine ⟨he.1, fun v w hw => ?_⟩
  rw [he.2 v w]
  exact trace_of_flat (hh.holomorphic i c hc y hy hi v w hw) (hf i _ hi _)

end Gauges
end NonlinearBKNMorphism.Subbundles.Adapted
