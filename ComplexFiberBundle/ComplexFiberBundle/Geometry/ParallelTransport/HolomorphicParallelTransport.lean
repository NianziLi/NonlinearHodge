import ComplexFiberBundle.Geometry.ParallelTransport.AllLocalLifts
import ComplexFiberBundle.Geometry.ParallelTransport.TransportComplexLinearity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Holomorphic parallel transport

Li and Sheng, Connections, metrics and Higgs fields on complex fiber
bundles, arXiv:2602.13838v3, Lemma 3.15, line 1315.

We work with the smooth bundle and integrable vertical complex structure
of Definition 2.1, the (1,0) lift of OneZeroConnection, and the genuine
complete transport of SmoothHorizontalTransport. We use the bracket
criteria for both lifting conditions, with no assumption of an atlas of
fiberwise holomorphic coordinates depending smoothly on the base.
The bracket conditions are tested on arbitrary smooth local sections,
including lifts with coefficients depending on both base and fiber.
For the real fiber differential L, the defect Jₜ L − L J₀ equals
2 Jₜ applied to the complex-antilinear part of L. Its evolution is
the intrinsic version of eq:dbarz_ODE. Propagation from arbitrary
starting times gives holomorphicity of both transport and its inverse.
The converse tests all real base velocities, using a bounded smooth
reparametrization in a chart to give paths on the full unit interval.

The subsequent radial trivialization lemma still requires joint
holomorphic dependence on the endpoint and the initial fiber point.
The parent comparison in Theorems 1.16 and 6.32 still requires the
geometry of arbitrary curve families, the moduli spaces and the
nonabelian Hodge comparison.
-/

open TopologicalSpace Set Filter
open scoped Topology ContDiff Manifold NNReal
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval velocity)
namespace ComplexFiberBundle.Geometry.ParallelTransport.Intrinsic
noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000
universe u

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S}
variable {P : ComplexBundle n m Y f}
omit [T2Space S] in
/-- A line in base coordinates, reparametrized by a smooth real scalar,
is smooth in every overlapping base chart. The chart transition only
needs one complex derivative: restrict it to the complex line and
use the one-variable Cauchy theorem. -/
theorem line_smooth (s : S) (x b : Coord n) (φ : ℝ → ℝ) (hd : ContDiff ℝ ∞ φ)
    (hi : ∀ t ∈ timeInterval, x + φ t • b ∈ (chartAt (Coord n) s).target) :
    SmoothBundlePath n (fun t => (chartAt (Coord n) s).symm (x + φ t • b)) := by
  let e := chartAt (Coord n) s
  let l : ℂ → Coord n := fun z => x + z • b
  have dl : Differentiable ℂ l := fun z =>
    (differentiableAt_const x).add ((differentiableAt_id (𝕜 := ℂ) (x := z)).smul (differentiableAt_const b))
  let a := fun t => Complex.ofRealCLM (φ t)
  have ha : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp hd
  have he (t : ℝ) : l (a t) = x + φ t • b := by
    change x + (φ t : ℂ) • b = _
    rw [Complex.coe_smul]
  have hp (t : ℝ) (ht : t ∈ timeInterval) : l (a t) ∈ e.target := by
    rw [he]
    exact hi t ht
  have hg : (fun t => e.symm (x + φ t • b)) = (fun t => e.symm (l (a t))) :=
    funext fun t => congrArg e.symm (he t).symm
  change SmoothBundlePath n (fun t => e.symm (x + φ t • b))
  rw [hg]
  constructor
  · intro t ht
    exact (ContinuousAt.comp (f := fun r => l (a r)) (g := e.symm)
      (e.symm.continuousAt (hp t ht))
      (ContinuousAt.comp (f := a) (g := l) dl.continuous.continuousAt
        ha.continuous.continuousAt)).continuousWithinAt
  intro s' t ht hq
  let d := chartAt (Coord n) s'
  have near : ∀ᶠ z in 𝓝 (a t), l z ∈ e.target ∧ e.symm (l z) ∈ d.source :=
    Filter.Eventually.and
    (dl.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds (hp t ht)) :
      ∀ᶠ z in 𝓝 (a t), l z ∈ e.target)
    ((ContinuousAt.comp (f := l) (g := e.symm) (e.symm.continuousAt (hp t ht)) dl.continuous.continuousAt).preimage_mem_nhds
      (d.open_source.mem_nhds hq))
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp near
  let W : ℂ → Coord n := fun z => d (e.symm (l z))
  have diff : DifferentiableOn ℂ W U := by
    intro z hz
    have dc : ContMDiffOn 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) 1 d d.source :=
      contMDiffOn_chart
    have ec : ContMDiffOn 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) 1 e.symm e.target :=
      contMDiffOn_chart_symm
    have de := ec.contMDiffAt (e.open_target.mem_nhds (sub hz).1)
    have dd := dc.contMDiffAt (d.open_source.mem_nhds (sub hz).2)
    have de' := (dd.comp (l z) de).contDiffAt.differentiableAt (by simp)
    exact (de'.comp z (dl z)).differentiableWithinAt
  have smooth : ContDiffOn ℝ ∞ W U := (diff.contDiffOn op).restrict_scalars ℝ
  exact ⟨a ⁻¹' U,W ∘ a,op.preimage ha.continuous,mem,
    smooth.comp ha.contDiffOn (fun _ h => h),fun _ _ => rfl⟩
omit [T2Space S] in
/-- A bounded sine reparametrization realizes every initial velocity, so
the converse need not extend an infinitesimal calculation by linearity. -/
theorem prescribe_speed (s p : S) (hp : p ∈ (chartAt (Coord n) s).source)
    (b : Coord n) : ∃ γ : ℝ → S, SmoothBundlePath n γ ∧ γ 0 = p ∧ speed n γ s 0 = b := by
  let e := chartAt (Coord n) s
  let x := e p
  have near : ∀ᶠ r : ℝ in 𝓝 0, x + r • b ∈ e.target := by
    have hc : ContinuousAt (fun r : ℝ => x + r • b) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    exact hc.preimage_mem_nhds (by
      simpa only [zero_smul,add_zero,x] using (e.open_target.mem_nhds (e.map_source hp)))
  obtain ⟨ε,he,hmem⟩ := Metric.mem_nhds_iff.mp near
  let δ := ε / 2
  have hδ : 0 < δ := half_pos he
  let φ (t : ℝ) := δ * Real.sin (t/δ)
  have hφ : ContDiff ℝ ∞ φ :=
    contDiff_const.mul ((contDiff_id.div_const δ).sin)
  have h0 : φ 0 = 0 := by simp [φ]
  have d0 : HasDerivAt φ 1 0 := by
    have d := ((Real.hasDerivAt_sin (0/δ)).comp (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).div_const δ)).const_mul δ
    simpa only [Function.comp_def,zero_div,Real.cos_zero,one_mul,one_div,
      mul_inv_cancel₀ hδ.ne'] using d
  have hin (t : ℝ) : x + φ t • b ∈ e.target := by
    apply hmem
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    change |δ * Real.sin (t / δ)| < ε
    rw [abs_mul,abs_of_pos hδ]
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hδ.le).trans_eq
      (mul_one δ)) (half_lt_self he)
  let γ := fun t => e.symm (x + φ t • b)
  refine ⟨γ,line_smooth s x b φ hφ (fun t _ => hin t),?_,?_⟩
  · unfold γ
    rw [h0,zero_smul,add_zero,e.left_inv hp]
  · have eq : (fun r => e (γ r)) = (fun r => x + φ r • b) :=
      funext fun r => e.right_inv (hin r)
    have dv : HasDerivAt (fun r => e (γ r)) b 0 := by
      rw [eq]
      simpa only [one_smul] using (d0.smul_const b).const_add x
    exact dv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 0
      (left_mem_Icc.mpr zero_le_one))

def start : TransportTime := ⟨0,left_mem_Icc.mpr zero_le_one⟩

/-- The intrinsic holomorphic transport criterion of Lemma 3.15. -/
theorem transport_on_generators_iff (A : OneZeroConnection P) (hc : CompleteConnection A) :
    RelativelyHolomorphic A ∧ MixedRelativelyHolomorphic A ↔
      ∀ (γ : ℝ → S) (hg : SmoothBundlePath n γ) (t : TransportTime),
        FiberBiholomorphic P (transport A hc γ hg start t) := by
  rw [bracket_iff]
  constructor
  · intro h γ hg t
    exact biholomorphic_transport hc hg h start t
  intro h i z hz b v
  let x := (P.chart i).symm z
  have hx : x ∈ (P.chart i).source := (P.chart i).map_target hz
  obtain ⟨γ,hg,h₀,hb⟩ := prescribe_speed i.1 (f x) (P.inBase i x hx) b
  let p : FiberAt f (γ start.val) := ⟨x,h₀.symm⟩
  have hp (t : TransportTime) : FiberHolomorphic P (transport A hc γ hg start t) := by
    obtain ⟨e,he,hd,_⟩ := h γ hg t
    rw [← he]
    exact hd
  have hd := recover_defect hc hg start p i hx hp v
  change defect A i (speed n γ i.1 0) (P.chart i ((P.chart i).symm z)) v = 0 at hd
  rw [hb,(P.chart i).right_inv hz] at hd
  exact hd

/-- Li and Sheng, Lemma 3.15 with both lifting conditions on all local
sections. The negative sign represents the given (1,0) lift (H_positive).
The positive sign represents its conjugate. Each bracket is required to
belong to the sum with the vertical (0,1) distribution. -/
theorem transport_iff (A : OneZeroConnection P) (hc : CompleteConnection A) :
    Lifting A (-(j0 n)) ∧ Lifting A (j0 n) ↔
      ∀ (γ : ℝ → S) (hg : SmoothBundlePath n γ) (t : TransportTime),
        FiberBiholomorphic P (transport A hc γ hg start t) := by
  rw [relative_iff,mixed_iff]
  exact transport_on_generators_iff A hc

end
end ComplexFiberBundle.Geometry.ParallelTransport.Intrinsic
