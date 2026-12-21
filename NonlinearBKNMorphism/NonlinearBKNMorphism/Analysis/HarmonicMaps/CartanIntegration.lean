import NonlinearBKNMorphism.Algebra.LieTheory.RealLieSection
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CartanContinuation

noncomputable section
open Filter Set Topology ChartedSpace IsManifold
open scoped Manifold ContDiff
open NzLean.Algebra.RealFormDifferentialExtension
open ComplexFiberBundle.Algebra.LieGroups.RealIntegration
namespace ComplexFiberBundle.Analysis.HarmonicMaps.CartanContinuation
set_option maxHeartbeats 2700000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000

variable {E X G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [IsTopologicalGroup G]
    {a : E →L[ℝ] E} {b : G → G}

private theorem germ_constant {z : X} {g : X → G}
    (h : g z = 1) (hd : ∀ᶠ t in 𝓝 z, LeftDeriv E g 0 t) :
    ∀ᶠ t in 𝓝 z, g t = 1 := by
  let e := unitChart E G
  have he : (1:G) ∈ e.source := mem_chart_source E _
  have ht : Tendsto g (𝓝 z) (𝓝 1) := atLimit hd.self_of_nhds.continuousAt h
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hd (ht (e.open_source.mem_nhds he)))
  have hc (t : X) (ht : t ∈ Metric.ball z r) :
      HasFDerivAt (fun x => e (g x)) (0 : X →L[ℝ] E) t := by
    have H := (hball ht).1.coord (hball ht).2
    simpa only [ContinuousLinearMap.comp_zero] using H
  filter_upwards [Metric.ball_mem_nhds z hr] with t htr
  apply e.injOn (hball htr).2 he
  exact (constantOnBall (f:=fun x => e (g x)) hr hc htr).trans (congrArg e h)

omit [LieGroup 𝓘(ℝ,E) ∞ G] [IsTopologicalGroup G] in
private theorem on_subgroup (K : Subgroup G) [ChartedSpace X K]
    [LieGroup 𝓘(ℝ,X) ∞ K]
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ K.subtype)
    {D : X →L[ℝ] X} {f : X → K} {z : X}
    (h : LeftDeriv X f D z) :
    LeftDeriv E (fun w => K.subtype (f w)) ((differential X E K.subtype).comp D) z := by
  have hj : HasFDerivAt (coordMap X E K.subtype) (differential X E K.subtype)
      (unitCoord X K) := by
    have d := hi 1
    rw [contMDiffAt_iff] at d
    have e := d.2.contDiffAt (by
      refine Filter.mem_of_superset Filter.univ_mem ?_
      intro x _
      exact ⟨x,rfl⟩)
    change ContDiffAt ℝ ∞ (fun w : X => chartAt E (K.subtype 1)
      (K.subtype ((unitChart X K).symm w))) (unitCoord X K) at e
    rw [map_one] at e
    exact (e.differentiableAt (by simp)).hasFDerivAt
  have e : unitCoord X K = unitChart X K ((f z)⁻¹ * f z) := by rw [inv_mul_cancel];rfl
  rw [e] at hj
  refine ⟨(hi _).continuousAt.comp h.based.cont,inv_mul_cancel _,?_⟩
  apply (hj.comp z h.based.diff).congr_of_eventuallyEq
  filter_upwards [h.based.cancel] with w hw
  exact congrArg (fun k => unitChart E G (K.subtype k)) hw.symm

private theorem liftTangent {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → G} {D : P →L[ℝ] E} {x : P}
    (h : LeftDeriv E f D x) (hs : f x ∈ (unitChart E G).source)
    (ht : Tangent a (unitChart E G).symm (fun z => b ((unitChart E G).symm z))
      (unitChart E G (f x))) : LeftDeriv E (fun y => b (f y)) (a.comp D) x := by
  let e := unitChart E G
  have he : ∀ᶠ y in 𝓝 x, e.symm (e (f y)) = f y := by
    filter_upwards [h.continuousAt (e.open_source.mem_nhds hs)] with y hy
    exact e.left_inv hy
  have hd := h.coord hs
  have h' : Tangent a f (fun y => b (f y)) x := by
    refine (Tangent.comp (u := fun y : P => e (f y)) (y := x) ht hd).congr ?_ ?_
    · filter_upwards [he] with y hy
      exact hy.symm
    · filter_upwards [he] with y hy
      exact congrArg b hy.symm
  obtain ⟨A,h1,h2⟩ := h'
  rw [h1.unique h] at h2
  exact h2


private theorem fixed_germ (hb : LocalGraph a b) (K : Subgroup G) [ChartedSpace X K]
    [LieGroup 𝓘(ℝ,X) ∞ K] (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ K.subtype)
    (ha : ∀ x, a (differential X E K.subtype x) = differential X E K.subtype x) :
    ∀ᶠ k in 𝓝 (1 : K), b k.val = k.val := by
  let e := unitChart X K
  let g : X → G := fun z => K.subtype (e.symm z)
  have ht : Tendsto g (𝓝 (unitCoord X K)) (𝓝 1) :=
    (atLimit (hi 1).continuousAt (map_one K.subtype)).comp (decodeLimit X K)
  have e0 : g (unitCoord X K) = 1 := by
    change K.subtype ((unitChart X K).symm (unitCoord X K)) = _
    rw [decodeOne,map_one]
  have he : (1:G) ∈ (unitChart E G).source := mem_chart_source E _
  have h : ∀ᶠ z in 𝓝 (unitCoord X K), b (g z) * (g z)⁻¹ = 1 := by
    apply germ_constant (E:=E) (g:=fun z => b (g z) * (g z)⁻¹)
    · simp only [e0,hb.one,inv_one,mul_one]
    filter_upwards [ht ((unitChart E G).open_source.mem_nhds he),
        ((encodeLimit E G).comp ht).eventually hb.tangent,e.open_target.mem_nhds (unitMem X K)]
      with z hz hz' hzt
    have h₁ := on_subgroup K hi (leftOfDecode (hasFDerivAt_id (𝕜:=ℝ) z) hzt)
    have h₂ := liftTangent h₁ hz hz'
    have heq : a.comp (differential X E K.subtype) = differential X E K.subtype :=
      ContinuousLinearMap.ext ha
    rw [← ContinuousLinearMap.comp_assoc,heq] at h₂
    exact h₂.quotient h₁
  filter_upwards [(encodeLimit X K).eventually h,e.open_source.mem_nhds
    (mem_chart_source X (1:K))] with k hk hke
  have hke' : g (unitChart X K k) = k.val := congrArg K.subtype (e.left_inv hke)
  rw [hke'] at hk
  exact mul_inv_eq_one.mp hk

private theorem involutive_germ (hb : LocalGraph a b) (ha : ∀ x, a (a x) = x) :
    ∀ᶠ g in 𝓝 (1 : G), b (b g) = g := by
  let e := unitChart E G
  let p := unitCoord E G
  have ht : Tendsto (fun z => b (e.symm z)) (𝓝 p) (𝓝 1) :=
    (atLimit hb.cont hb.one).comp (decodeLimit E G)
  have he : (1:G) ∈ e.source := mem_chart_source E _
  have h : ∀ᶠ z in 𝓝 p, b (b (e.symm z)) * (e.symm z)⁻¹ = 1 := by
    apply germ_constant (E:=E) (g:=fun z => b (b (e.symm z)) * (e.symm z)⁻¹)
    · simp only [e,p,decodeOne,hb.one,inv_one,mul_one]
    filter_upwards [hb.tangent,ht (e.open_source.mem_nhds he),
        ((encodeLimit E G).comp ht).eventually hb.tangent] with z hz hs hd
    obtain ⟨D,h₁,h₂⟩ := hz
    have h₃ := liftTangent h₂ hs hd
    have heq : a.comp (a.comp D) = D := ContinuousLinearMap.ext (fun v => ha _)
    rw [heq] at h₃
    exact h₃.quotient h₁
  filter_upwards [(encodeLimit E G).eventually h,e.open_source.mem_nhds he] with x hx hxe
  rw [show e.symm (unitChart E G x) = x from e.left_inv hxe] at hx
  exact mul_inv_eq_one.mp hx

private theorem smoothHomOfUnitChart
    {E F U K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Group U] [TopologicalSpace U] [ChartedSpace E U]
    [Group K] [TopologicalSpace K] [ChartedSpace F K]
    [LieGroup 𝓘(ℝ,E) ∞ U] [LieGroup 𝓘(ℝ,F) ∞ K]
    (f : U →* K) (hc : ContinuousAt f 1)
    (hs : ContDiffAt ℝ ∞ (coordMap E F f) (unitCoord E U)) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f := by
  have h1 : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f 1 := by
    apply contMDiffAt_iff.mpr
    refine ⟨hc,?_⟩
    apply ContDiffAt.contDiffWithinAt
    change ContDiffAt ℝ ∞ (fun z : E => chartAt F (f 1)
      (f ((chartAt E (1 : U)).symm z))) (unitCoord E U)
    rw [map_one]
    exact hs
  intro x
  have c : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun _ : U => x⁻¹) := contMDiff_const
  have i : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (id : U → U) := contMDiff_id
  have l : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun y : U => x⁻¹ * y) := c.mul i
  have d : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f (x⁻¹ * x) := by
    rw [inv_mul_cancel]
    exact h1
  have r : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (fun _ : U => f x) := contMDiff_const
  have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞
      (fun y => f x * f (x⁻¹ * y)) x := (r x).mul (d.comp x (l x))
  simpa only [map_mul,map_inv,mul_inv_cancel_left] using h

private theorem propagateEq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (P : X → Prop) (a : X) (ha : P a)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, P y ↔ P x) : ∀ x, P x := by
  let s := {x | P x}
  have ho : IsOpen s := isOpen_iff_mem_nhds.mpr fun x hx =>
    (h x).mono fun _ hy => hy.mpr hx
  have hc : IsOpen sᶜ := isOpen_iff_mem_nhds.mpr fun x hx =>
    (h x).mono fun _ hy hpy => hx (hy.mp hpy)
  intro x
  by_contra hn
  have hu : (univ : Set X) ⊆ s ∪ sᶜ := fun y _ => Classical.em (y ∈ s)
  obtain ⟨z,_,hz,hz'⟩ := isPreconnected_univ s sᶜ ho hc hu
    ⟨a,mem_univ a,ha⟩ ⟨x,mem_univ x,hn⟩
  exact hz' hz


/-- Integrate a reflection of the Lie algebra fixing the Lie algebra of
a retract subgroup. There is no simple connectivity requirement on G. -/
theorem integrateReflection [ConnectedSpace G] [FiniteDimensional ℝ E]
    (K : Subgroup G) [ChartedSpace X K] [LieGroup 𝓘(ℝ,X) ∞ K]
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ K.subtype)
    (ha : ∀ x, a (differential X E K.subtype x) = differential X E K.subtype x)
    (hs : ∀ x, a (a x) = x)
    (hbr : ∀ x y, a (tangentBracket ℝ E G x y) = tangentBracket ℝ E G (a x) (a y))
    (H : G × unitInterval → G) (hH : Continuous H)
    (h0 : ∀ g, H (g,0) = g) (hEnd : ∀ g, H (g,1) ∈ K)
    (hK : ∀ g ∈ K, ∀ t, H (g,t) = g) :
    ∃ f : G →* G, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f ∧ Function.Involutive f ∧
      (∀ k ∈ K, f k = k) ∧ differential E E f = a := by
  obtain ⟨b,hb⟩ := localGraph (G:=G) (K:=G) a hbr
  obtain ⟨f,hf,hfix⟩ := extendRetract E K H hH h0 hEnd hK b hb.one
    (fixed_germ hb K hi ha) hb.multiplication
  have cf : ContinuousAt f 1 :=
    (atLimit hb.cont hf.eq_of_nhds.symm).congr' hf.symm
  have eq : coordMap E E f =ᶠ[𝓝 (unitCoord E G)] coordMap E E b := by
    filter_upwards [(decodeLimit E G).eventually hf] with z hz
    exact congrArg (unitChart E G) hz
  have sf : ContDiffAt ℝ ∞ (coordMap E E f) (unitCoord E G) :=
    hb.smooth.congr_of_eventuallyEq eq
  have df : HasFDerivAt (coordMap E E f) a (unitCoord E G) :=
    hb.derivative.congr_of_eventuallyEq eq
  refine ⟨f,smoothHomOfUnitChart f cf sf,?_,hfix,df.fderiv⟩
  have loc : ∀ᶠ x in 𝓝 (1:G), f (f x) = x := by
    filter_upwards [hf,(atLimit hb.cont hb.one).eventually hf,involutive_germ hb hs]
      with x hx hx' he
    exact (congrArg f hx).trans (hx'.trans he)
  refine propagateEq (fun x => f (f x) = x) (1:G) (by simp) ?_
  intro x
  have lim : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 (1:G)) :=
    atLimit (continuousAt_const.mul continuousAt_id) (inv_mul_cancel _)
  filter_upwards [lim.eventually loc] with y hy
  rw [map_mul,map_mul,map_inv,map_inv] at hy
  constructor
  · intro h
    rw [h] at hy
    exact inv_injective (mul_right_cancel hy)
  · intro h
    rw [h] at hy
    exact mul_left_cancel hy

end ComplexFiberBundle.Analysis.HarmonicMaps.CartanContinuation
end
