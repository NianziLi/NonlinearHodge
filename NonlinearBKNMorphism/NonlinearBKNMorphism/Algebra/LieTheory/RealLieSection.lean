import NonlinearBKNMorphism.Algebra.LieTheory.RealLieGraph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
Li–Sheng, Associated bundles, Definition 2.34. Invert the first
projection of the integral patch, then compare it with its left
translates. Equality of the two left derivatives makes the quotient
locally constant, giving the multiplication law on a product neighborhood.
-/

open Filter Set Topology ChartedSpace IsManifold
open scoped Manifold ContDiff
open NzLean.Algebra.RealFormDifferentialExtension

namespace ComplexFiberBundle.Algebra.LieGroups.RealIntegration

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

private theorem inverseAtZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : E → E} (hc : ContDiffAt ℝ ∞ P 0)
    (hd : HasFDerivAt P (ContinuousLinearMap.id ℝ E) 0) :
    ∃ s : E → E, s (P 0) = 0 ∧ ContDiffAt ℝ ∞ s (P 0) ∧
      ∀ᶠ z in 𝓝 (P 0), P (s z) = z := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L := ContinuousLinearEquiv.refl ℝ E
  have d : HasFDerivAt P (L : E →L[ℝ] E) 0 := hd
  have ds : HasStrictFDerivAt P (L : E →L[ℝ] E) 0 := by
    exact hc.hasStrictFDerivAt d (by decide)
  let e := ds.toOpenPartialHomeomorph P
  have he : (0 : E) ∈ e.source := ds.mem_toOpenPartialHomeomorph_source
  have ht : P 0 ∈ e.target := e.map_source he
  refine ⟨e.symm,e.left_inv he,?_,?_⟩
  · exact hc.to_localInverse (f' := L) d (by decide)
  · filter_upwards [e.open_target.mem_nhds ht] with z hz
    exact e.right_inv hz

private theorem nearDifferentiable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {p : E} (h : ContDiffAt ℝ ∞ f p) :
    ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ f z := by
  have h1 : ContDiffAt ℝ 1 f p := h.of_le (by decide)
  exact (h1.eventually (by decide)).mono fun _ hz => hz.differentiableAt_one

variable {E F G K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [Group K] [TopologicalSpace K] [ChartedSpace F K]

structure LocalGraph (a : E →L[ℝ] F) (b : G → K) : Prop where
  one : b 1 = 1
  cont : ContinuousAt b 1
  smooth : ContDiffAt ℝ ∞ (coordMap E F b) (unitCoord E G)
  tangent : ∀ᶠ z in 𝓝 (unitCoord E G),
    Tangent a (unitChart E G).symm (fun t => b ((unitChart E G).symm t)) z

variable [IsManifold 𝓘(ℝ,E) ∞ G] [LieGroup 𝓘(ℝ,E) ∞ G] [IsTopologicalGroup G]
  [IsManifold 𝓘(ℝ,F) ∞ K] [LieGroup 𝓘(ℝ,F) ∞ K] [IsTopologicalGroup K]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {a : E →L[ℝ] F} {b : G → K}

private theorem fromPatch {f : E → G} {g : E → K}
    (h : Patch a (ContinuousLinearMap.id ℝ E) f g) :
    ∃ b : G → K, LocalGraph a b := by
  let e := unitChart E G
  let p := unitCoord E G
  let P := fun z => e (f z)
  have p0 : P 0 = p := by
    change e (f 0) = p
    rw [h.dom.val]
    rfl
  obtain ⟨s,s0,cs,hs⟩ := inverseAtZero (P := P) h.domSmooth h.dom.diff
  rw [p0] at s0 cs hs
  have ts := atLimit cs.continuousAt s0
  let b := fun u => g (s (e u))
  have hb : b 1 = 1 := (congrArg g s0).trans h.cod.val
  have tb : Tendsto b (𝓝 (1 : G)) (𝓝 (1 : K)) :=
    (atLimit h.cod.cont h.cod.val).comp (ts.comp (encodeLimit E G))
  have tf : Tendsto (fun z => f (s z)) (𝓝 p) (𝓝 (1 : G)) :=
    (atLimit h.dom.cont h.dom.val).comp ts
  have agree : ∀ᶠ z in 𝓝 p, f (s z) = e.symm z ∧ g (s z) = b (e.symm z) := by
    filter_upwards [hs,tf (e.open_source.mem_nhds (mem_chart_source E (1 : G))),
      e.open_target.mem_nhds (unitMem E G)] with z hz hf ht
    constructor
    · exact (e.left_inv hf).symm.trans (congrArg e.symm hz)
    · change g (s z) = g (s (e (e.symm z)))
      rw [e.right_inv ht]
  refine ⟨b,hb,?_,?_,?_⟩
  · unfold ContinuousAt
    rw [hb]
    exact tb
  · have hcs : ContDiffAt ℝ ∞ (fun z => unitChart F K (g z)) (s p) := by
      rw [s0]
      exact h.codSmooth
    refine (hcs.comp p cs).congr_of_eventuallyEq ?_
    filter_upwards [agree] with z hz
    exact congrArg (unitChart F K) hz.2.symm
  · filter_upwards [nearNear agree,ts.eventually h.tangent,nearDifferentiable cs]
      with z hz ht hd
    refine (ht.comp hd.hasFDerivAt).congr ?_ ?_
    · filter_upwards [hz] with w hw
      exact hw.1.symm
    · filter_upwards [hz] with w hw
      exact hw.2.symm

theorem localGraph (a : E →L[ℝ] F)
    (ha : ∀ u v, a (tangentBracket ℝ E G u v) = tangentBracket ℝ F K (a u) (a v)) :
    ∃ b : G → K, LocalGraph a b := by
  obtain ⟨f,g,h⟩ := graphPatch (G := G) (K := K) a ha
  exact fromPatch h

theorem LocalGraph.derivative (h : LocalGraph a b) :
    HasFDerivAt (coordMap E F b) a (unitCoord E G) := by
  obtain ⟨D,hf,hg⟩ := h.tangent.self_of_nhds
  have eq := hf.unique (basedDecode E G).left
  rw [eq] at hg
  have he : b ((unitChart E G).symm (unitCoord E G)) = 1 := by
    rw [decodeOne,h.one]
  exact (hg.at_one he).diff

private theorem liftTangent {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → G} {D : P →L[ℝ] E} {x : P}
    (h : LeftDeriv E f D x) (hs : f x ∈ (unitChart E G).source)
    (ht : Tangent a (unitChart E G).symm (fun z => b ((unitChart E G).symm z))
      (unitChart E G (f x))) : LeftDeriv F (fun y => b (f y)) (a.comp D) x := by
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

/-- Left translates of the graph through a point coincide as germs.
The ball in the second variable is chosen uniformly in the first. -/
theorem LocalGraph.multiplication (h : LocalGraph a b) :
    ∀ᶠ q in 𝓝 ((1 : G),(1 : G)), b (q.1 * q.2) = b q.1 * b q.2 := by
  let e := unitChart E G
  let k := unitChart F K
  let p := unitCoord E G
  let u := fun w : G × E => w.1 * e.symm w.2
  let W := fun w : G × E => b (u w) * (b w.1 * b (e.symm w.2))⁻¹
  have tf : Tendsto (fun w : G × E => w.1) (𝓝 ((1 : G),p)) (𝓝 (1 : G)) :=
    continuous_fst.continuousAt
  have ts : Tendsto (fun w : G × E => w.2) (𝓝 ((1 : G),p)) (𝓝 p) :=
    continuous_snd.continuousAt
  have td : Tendsto (fun w : G × E => e.symm w.2) (𝓝 ((1 : G),p)) (𝓝 (1 : G)) :=
    (decodeLimit E G).comp ts
  have tu : Tendsto u (𝓝 ((1 : G),p)) (𝓝 (1 : G)) := by
    simpa only [one_mul] using tf.mul td
  have tb := atLimit h.cont h.one
  have tw : Tendsto W (𝓝 ((1 : G),p)) (𝓝 (1 : K)) := by
    simpa only [W,Function.comp_apply,one_mul,inv_one] using
      (tb.comp tu).mul (((tb.comp tf).mul (tb.comp td)).inv)
  have he : (1 : G) ∈ e.source := mem_chart_source E _
  have hk : (1 : K) ∈ k.source := mem_chart_source F _
  have dw : ∀ᶠ w in 𝓝 ((1 : G),p), W w ∈ k.source ∧
      HasFDerivAt (fun z => k (W (w.1,z))) (0 : E →L[ℝ] F) w.2 := by
    filter_upwards [tw (k.open_source.mem_nhds hk),tu (e.open_source.mem_nhds he),
      ts.eventually h.tangent,((encodeLimit E G).comp tu).eventually h.tangent]
      with w hw hu h1 h2
    obtain ⟨D,d1,d2⟩ := h1
    have du := d1.lmul w.1
    have db := liftTangent du hu h2
    have dp := d2.lmul (b w.1)
    have dz := (db.quotient dp).coord hw
    refine ⟨hw,?_⟩
    simpa only [ContinuousLinearMap.comp_zero] using dz
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp dw
  obtain ⟨r,hr,hrt⟩ := Metric.mem_nhds_iff.mp ht
  have t1 : Tendsto (fun q : G × G => q.1)
      (𝓝 ((1 : G),(1 : G))) (𝓝 (1 : G)) := continuous_fst.continuousAt
  have t2 : Tendsto (fun q : G × G => q.2)
      (𝓝 ((1 : G),(1 : G))) (𝓝 (1 : G)) := continuous_snd.continuousAt
  filter_upwards [t1 hs,t2 (e.open_source.mem_nhds he),
    ((encodeLimit E G).comp t2) (Metric.ball_mem_nhds p hr)] with q hq hq' hball
  change q.2 ∈ e.source at hq'
  change e q.2 ∈ Metric.ball p r at hball
  have data (z : E) (hz : z ∈ Metric.ball p r) : W (q.1,z) ∈ k.source ∧
      HasFDerivAt (fun y => k (W (q.1,y))) (0 : E →L[ℝ] F) z :=
    hst (show (q.1,z) ∈ s ×ˢ t from ⟨hq,hrt hz⟩)
  have eq : k (W (q.1,e q.2)) = k (W (q.1,p)) :=
    constantOnBall (f := fun z => k (W (q.1,z))) hr
      (fun z hz => (data z hz).2) hball
  have w0 : W (q.1,p) = 1 := by
    have hp : e.symm p = 1 := decodeOne E G
    simp [W,u,hp,h.one]
  rw [w0] at eq
  have eq' := congrArg k.symm eq
  rw [k.left_inv (data (e q.2) hball).1,k.left_inv hk] at eq'
  change b (q.1 * e.symm (e q.2)) * (b q.1 * b (e.symm (e q.2)))⁻¹ = 1 at eq'
  rw [e.left_inv hq'] at eq'
  calc
    b (q.1 * q.2) = (b (q.1 * q.2) * (b q.1 * b q.2)⁻¹) * (b q.1 * b q.2) := by
      rw [mul_assoc,inv_mul_cancel,mul_one]
    _ = b q.1 * b q.2 := by rw [eq',one_mul]

end

end ComplexFiberBundle.Algebra.LieGroups.RealIntegration
