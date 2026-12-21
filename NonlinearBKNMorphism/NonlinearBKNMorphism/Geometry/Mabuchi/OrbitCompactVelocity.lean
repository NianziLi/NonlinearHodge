import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedIdentityRealForm
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCompactRealForm

/-!
The intrinsic compact real form is a compact real form in terms of
velocities of globally smooth curves, as used for the harmonic target.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open NzLean.NonlinearHarmonicMetrics.Definition515
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

/-- The tangent chart used to normalize the exponential is exactly the
identity chart used to read off the real-time velocity. -/
private theorem expVelocityIdentity {G : ComplexManifold.{0}} [Group G.carrier]
    (c : ExpChart G.carrier G.model)
    (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp) :
    HasFDerivAt (chartAt G.model (1 : G.carrier) ∘ c.exp)
      (ContinuousLinearMap.id ℝ G.model) 0 := by
  let e := chartAt G.model (1 : G.carrier)
  have hs : c.exp 0 ∈ e.source := by rw [c.exp_zero]; exact mem_chart_source _ _
  have d : DifferentiableAt ℂ (e ∘ c.exp) 0 :=
    mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart (I := 𝓘(ℂ,G.model)) (1 : G.carrier)).mdifferentiableAt hs).comp
        0 (hol 0))
  have de : fderiv ℂ (e ∘ c.exp) 0 = ContinuousLinearMap.id ℂ G.model := by
    apply ContinuousLinearMap.ext
    intro v
    have h := hd v
    rw [chartD,mfderiv,ite_eq_left (hol 0)] at h
    change fderivWithin ℂ (chartAt G.model (c.exp 0) ∘ c.exp ∘
      (chartAt G.model (0 : G.model)).symm) (range (id : G.model → G.model))
      (chartAt G.model (0 : G.model) 0) v = v at h
    rw [Set.range_id,fderivWithin_univ,c.exp_zero] at h
    exact h
  have h := d.hasFDerivAt
  rw [de] at h
  exact h.restrictScalars ℝ

/-- For a compact subgroup, all velocities of smooth subgroup curves
are precisely the generators of holomorphic one-parameter subgroups
whose real locus lies in the subgroup. -/
theorem orbitVelocity_iff (G : ComplexManifold.{0}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [IsTopologicalGroup G.carrier]
    (K : Subgroup G.carrier) (hK : IsCompact (K : Set G.carrier)) (v : G.model) :
    subgroupVelocity G K v ↔ v ∈ subgroupLie G.model G.carrier K := by
  obtain ⟨c,hd,hol,di,ha⟩ := generalExponentialChart G.model G.carrier
  rw [← lie_eq_subgroupLie (G := G) c K hK hd hol ha]
  let e := chartAt G.model (1 : G.carrier)
  have he : (1 : G.carrier) ∈ e.source := mem_chart_source _ _
  have de := expVelocityIdentity (G := G) c hd hol
  constructor
  · rintro ⟨γ,h₀,hγ,hc,hv⟩
    have hlim : Tendsto γ (𝓝 0) (𝓝 1) := h₀ ▸ hc.continuous.tendsto 0
    have ht : (1 : G.carrier) ∈ c.exp.target := by
      simpa only [c.exp_zero] using c.exp.map_source c.zero_mem
    have hz : c.exp.symm (γ 0) = 0 := by
      rw [h₀,← c.exp_zero,c.exp.left_inv c.zero_mem]
    let d := c.exp.symm ∘ e.symm
    have ds : DifferentiableAt ℂ d (e (γ 0)) := by
      rw [h₀]
      have h : MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp.symm (e.symm (e 1)) := by
        rw [e.left_inv he]
        exact di.self_of_nhds
      exact mdifferentiableAt_iff_differentiableAt.mp (h.comp _
        ((mdifferentiable_chart (I := 𝓘(ℂ,G.model)) (1 : G.carrier)).mdifferentiableAt_symm
          (e.map_source he)))
    let w := fderiv ℝ d (e (γ 0)) v
    have dw : HasDerivAt (fun t : ℝ => c.exp.symm (γ t)) w 0 := by
      refine ((ds.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hv).congr_of_eventuallyEq ?_
      filter_upwards [hlim.eventually (e.open_source.mem_nhds he)] with t h
      exact congrArg c.exp.symm (e.left_inv h).symm
    have dw' : HasDerivAt (fun t : ℝ => e (γ t)) w 0 := by
      have de' : HasFDerivAt (e ∘ c.exp) (ContinuousLinearMap.id ℝ G.model)
          (c.exp.symm (γ 0)) := by rw [hz]; exact de
      refine (de'.comp_hasDerivAt 0 dw).congr_of_eventuallyEq ?_
      filter_upwards [hlim.eventually (c.exp.open_target.mem_nhds ht)] with t h
      exact congrArg e (c.exp.right_inv h).symm
    rw [dw'.unique hv] at dw
    exact subgroupRightVelocity c K hK γ h₀ (hlim.mono_left nhdsWithin_le_nhds)
      hγ v dw.hasDerivWithinAt
  · intro hv
    have he' : ContMDiff 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) ∞ c.exp := by
      intro x
      exact Submersion.smoothAt_of_holomorphicCoordinate isOpen_univ
        (fun y _ => hol y) x (mem_univ x)
    have line : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,G.model) ∞ (fun t : ℝ => t • v) :=
      contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
    have dline : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
    have de' : HasFDerivAt (e ∘ c.exp) (ContinuousLinearMap.id ℝ G.model)
        ((0 : ℝ) • v) := by rw [zero_smul]; exact de
    have dv := de'.comp_hasDerivAt (0 : ℝ) dline
    exact ⟨fun t : ℝ => c.exp (t • v),by simp only [zero_smul,c.exp_zero],hv,
      he'.comp line,dv⟩

/-- The compact real form hypothesis used by the intrinsic heat solver. -/
theorem orbitCompactVelocity (G : ComplexManifold.{0}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [IsTopologicalGroup G.carrier]
    (K : Subgroup G.carrier) (h : CompactRealForm G.model K) :
    CompactRealFormVelocity G K := by
  obtain ⟨hK,L,hL,hd,ht⟩ := h
  have vel (v : G.model) : subgroupVelocity G K v ↔ v ∈ L := by
    rw [orbitVelocity_iff G K hK]
    exact hL ▸ Iff.rfl
  refine ⟨hK,fun v => ?_⟩
  obtain ⟨x,hx,_,⟨y,hy,rfl⟩,he⟩ :=
    Submodule.mem_sup.mp (show v ∈ L ⊔ imaginary L from ht.symm ▸ Submodule.mem_top)
  change x + Complex.I • y = v at he
  refine ⟨(x,y),⟨(vel x).mpr hx,(vel y).mpr hy,he.symm⟩,?_⟩
  rintro ⟨a,b⟩ ⟨ha,hb,e⟩
  change v = a + Complex.I • b at e
  have hs : a - x = Complex.I • (y - b) := by
    rw [smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr ((e.symm.trans he.symm).trans (add_comm _ _))
  have ea := sub_eq_zero.mp (Submodule.disjoint_def.mp hd _
    (L.sub_mem ((vel a).mp ha) hx)
    (show a - x ∈ imaginary L from ⟨y-b,L.sub_mem hy ((vel b).mp hb),hs.symm⟩))
  have eb : b = y := smul_right_injective G.model Complex.I_ne_zero
    (add_left_cancel (show x + Complex.I • b = x + Complex.I • y by
      simpa only [ea] using e.symm.trans he.symm))
  exact Prod.ext ea eb

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
