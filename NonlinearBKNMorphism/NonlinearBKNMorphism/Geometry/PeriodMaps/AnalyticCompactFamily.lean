import NonlinearBKNMorphism.Geometry.Mabuchi.SmoothMapsOnCompact
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAnalytic

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.Mabuchi
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NonlinearHodge.PaperGeometry.LocalDolbeault

namespace ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [CompleteSpace V] {K : Set F} [CompactSpace ↥K] {x : E} {f : E → F → V}

/-- Restrict a parameter family to the compact set where this restriction
is continuous. The choice of zero elsewhere plays no role near a good parameter. -/
def compactFamily (f : E → F → V) (K : Set F) (t : E) : C(↥K,V) :=
  ContinuousMap.mkD (fun y : ↥K => f t y.val) 0

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [CompleteSpace V] in
private theorem uniform_holomorphic
    (hf : ∀ y ∈ K, ∀ᶠ p in 𝓝 (x,y), DifferentiableAt ℂ (Function.uncurry f) p) :
    ∀ᶠ t in 𝓝 x, ∀ y ∈ K, ∀ᶠ p in 𝓝 (t,y), DifferentiableAt ℂ (Function.uncurry f) p := by
  have hk : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  exact hk.eventually_forall_of_forall_eventually fun y hy => (hf y hy).eventually_nhds

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [CompleteSpace V] in
theorem compactFamily_eventually
    (hf : ∀ y ∈ K, ∀ᶠ p in 𝓝 (x,y), DifferentiableAt ℂ (Function.uncurry f) p) :
    ∀ᶠ t in 𝓝 x, ∀ y : ↥K, compactFamily f K t y = f t y.val := by
  filter_upwards [uniform_holomorphic hf] with t ht
  have hc : Continuous (fun y : ↥K => f t y.val) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact ((ht y.val y.property).self_of_nhds.continuousAt).comp
      (f := fun z : ↥K => (t,z.val)) (continuousAt_const.prodMk continuousAt_subtype_val)
  exact fun _ => ContinuousMap.mkD_apply_of_continuous hc

/-- The real derivative in the sup norm exists by compactness and its
complex linearity follows after each point evaluation. -/
theorem differentiableAt_compactFamily
    (hf : ∀ y ∈ K, ∀ᶠ p in 𝓝 (x,y), DifferentiableAt ℂ (Function.uncurry f) p)
    {g : E → C(↥K,V)} (hg : ∀ᶠ t in 𝓝 x, ∀ y : ↥K, g t y = f t y.val) :
    DifferentiableAt ℂ g x := by
  obtain ⟨W,hW,ho,hx⟩ := eventually_nhds_iff.mp ((uniform_holomorphic hf).and hg)
  let d := fun (t : E) (y : ↥K) =>
    (fderiv ℝ (Function.uncurry f) (t,y.val)).comp (ContinuousLinearMap.inl ℝ E F)
  have hd : ContinuousOn (Function.uncurry d) (W ×ˢ univ) := by
    intro p hp
    have hs := contDiffAt_of_eventually_differentiableAt ((hW p.1 hp.1).1 p.2 p.2.property)
    have hs' : ContDiffAt ℝ ∞ (fderiv ℝ (Function.uncurry f)) (p.1,p.2.val) :=
      hs.fderiv_right (by simp)
    have he : ContinuousAt (fun q : E × ↥K => (q.1,q.2.val)) p :=
      continuousAt_fst.prodMk (continuousAt_subtype_val.comp continuousAt_snd)
    exact ((hs'.continuousAt.comp (f := fun q : E × ↥K => (q.1,q.2.val)) he).clm_comp
      (continuousAt_const (y := ContinuousLinearMap.inl ℝ E F))).continuousWithinAt
  have hs (t) (ht : t ∈ W) (y : ↥K) : HasFDerivAt (fun s => g s y) (d t y) t := by
    have hu := (((hW t ht).1 y y.property).self_of_nhds.restrictScalars ℝ).hasFDerivAt
    apply (hu.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t y.val)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds ht] with s hs
    exact (hW s hs).2 y
  obtain ⟨L,hL,hv⟩ := hasFDerivAt_on_compact_parameter ho hd hs hx
  apply differentiableAt_of_dbar_eq_zero hL.differentiableAt
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousMap.ext
  intro y
  change (2 : ℂ)⁻¹ • (fderiv ℝ g x v y +
    Complex.I • fderiv ℝ g x (Complex.I • v) y) = 0
  rw [hL.fderiv,hv,hv]
  let A := fderiv ℂ (Function.uncurry f) (x,y.val)
  have ha : fderiv ℝ (Function.uncurry f) (x,y.val) = A.restrictScalars ℝ :=
    ((hf _ y.property).self_of_nhds.hasFDerivAt.restrictScalars ℝ).fderiv
  unfold d
  rw [ha]
  change (2 : ℂ)⁻¹ • (A (v,0) + Complex.I • A (Complex.I • v,0)) = 0
  rw [show (Complex.I • v,(0:F)) = Complex.I • (v,(0:F)) by simp, map_smul,
    smul_smul,Complex.I_mul_I,neg_one_smul,add_neg_cancel,smul_zero]

/-- Holomorphic dependence on a neighborhood gives a norm-convergent
power series with coefficients in C(K,V). -/
theorem analyticAt_compactFamily
    (hf : ∀ y ∈ K, ∀ᶠ p in 𝓝 (x,y), DifferentiableAt ℂ (Function.uncurry f) p)
    {g : E → C(↥K,V)} (hg : ∀ᶠ t in 𝓝 x, ∀ y : ↥K, g t y = f t y.val) :
    AnalyticAt ℂ g x := by
  obtain ⟨W,hW,ho,hx⟩ := eventually_nhds_iff.mp
    ((uniform_holomorphic hf).and hg.eventually_nhds)
  have hd : DifferentiableOn ℂ g W := fun t ht =>
    (differentiableAt_compactFamily (hW t ht).1 (hW t ht).2).differentiableWithinAt
  exact differentiableOn_analyticOnNhd ho hd x hx

end ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
end
