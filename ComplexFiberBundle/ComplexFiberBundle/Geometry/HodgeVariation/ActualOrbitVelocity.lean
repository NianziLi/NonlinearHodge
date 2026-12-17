import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyOrbitDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.TensorPointValues

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

variable {P E S G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [TopologicalSpace S]

/-- The actual principal flow is smooth near time zero in every bundle
chart. Its initial value and initial velocity hold in a neighborhood of
the spatial point in that same chart. -/
theorem inChart_flow {A : Atlas P E S G ι} {X : ι → E → E} {r : ℝ}
    {ψ : ℝ → P → P} {φ : ℝ → S → S} (h : BundleFlow A X r ψ φ)
    {i : ι} {x : E} (hx : x ∈ (A.c i).target) :
    ContDiffAt ℝ ∞ (inChart A ψ i) (0,x) ∧
    (∀ᶠ y in 𝓝 x, inChart A ψ i (0,y) = y) ∧
    (∀ᶠ y in 𝓝 x, HasDerivAt (fun t => inChart A ψ i (t,y)) (X i y) 0) := by
  have h₀ : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr h.pos,h.pos⟩
  refine ⟨?_,?_,?_⟩
  · obtain ⟨j,D,F,hj,hd,H,coords⟩ := h.smooth ((A.c i).symm x)
    let γ := fun q : ℝ × E => (q.1,A.c j ((A.c i).symm q.2))
    have hγ : ContDiffAt ℝ ∞ γ (0,x) :=
      contDiffAt_fst.prodMk ((A.change i j x hx hj).comp (f := Prod.snd) (0,x) contDiffAt_snd)
    have hn : Ioo (-r) r ×ˢ D ∈ 𝓝 (γ (0,x)) :=
      (isOpen_Ioo.prod H.op).mem_nhds ⟨h₀,hd⟩
    have hF : ContDiffAt ℝ ∞ (F ∘ γ) (0,x) :=
      (H.sm.contDiffAt hn).comp (f := γ) (0,x) hγ
    have ht : (F ∘ γ) (0,x) ∈ (A.c j).target :=
      H.val (show γ (0,x) ∈ _ from ⟨h₀,hd⟩)
    have hs : (A.c j).symm ((F ∘ γ) (0,x)) ∈ (A.c i).source := by
      change (A.c j).symm (F (0,A.c j ((A.c i).symm x))) ∈ (A.c i).source
      rw [H.init _ hd,(A.c j).left_inv hj]
      exact (A.c i).map_target hx
    have near : ContinuousAt (fun q : ℝ × E => (A.c i).symm q.2) (0,x) :=
      ((A.c i).symm.continuousAt hx).comp (f := Prod.snd) continuousAt_snd
    apply ((A.change j i _ ht hs).comp (f := F ∘ γ) (0,x) hF).congr_of_eventuallyEq
    filter_upwards [hγ.continuousAt.preimage_mem_nhds hn,
      near.eventually ((A.c j).open_source.eventually_mem hj)] with q hq hq'
    have he := (coords q.1 hq.1 (A.c j ((A.c i).symm q.2)) hq.2).1
    rw [(A.c j).left_inv hq'] at he
    exact congrArg (A.c i) he
  · filter_upwards [(A.c i).open_target.eventually_mem hx] with y hy
    exact (congrArg (A.c i) (h.init ((A.c i).symm y))).trans ((A.c i).right_inv hy)
  · filter_upwards [(A.c i).open_target.eventually_mem hx] with y hy
    have hs : ψ 0 ((A.c i).symm y) ∈ (A.c i).source := by
      rw [h.init]
      exact (A.c i).map_target hy
    have d := (h.solves ((A.c i).symm y) 0 h₀).2 i hs
    change HasDerivAt (fun t => inChart A ψ i (t,y))
      (X i (A.c i (ψ 0 ((A.c i).symm y)))) 0 at d
    rwa [h.init,(A.c i).right_inv hy] at d

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {P S E G ι : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B Z F : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {U : Set B}
    {K : ι → B × E → B →L[ℝ] E}
    {J : ι → B × E → E →L[ℝ] E} {Φ : ι → B × E → E →L[ℝ] Z}
    {b : B}


/-- Every generator of the infinitesimal orbit space is the actual
derivative of pullback by the bundle flow in every real coordinate. -/
theorem derivative (h : HolomorphicPair A F U K J Φ) (hb : b ∈ U)
    [FiniteDimensional ℝ E] (X : fields A)
    {r : ℝ} {ψ : ℝ → P → P} {φ : ℝ → S → S}
    (flow : BundleFlow A X.val r ψ φ) (i : ι) (x : (A.c i).target) (u : E) :
    HasDerivAt (pullPair (J i) (Φ i) b x.val (inChart A ψ i) u)
      (orbitMap A J Φ b X i x u) 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨hf,hi,hd⟩ := inChart_flow flow x.property
  have sm := h.smooth b hb i x.val x.property
  obtain ⟨e,d⟩ := tangent hf (fieldD X i x) hi hd
  have dt := d.clm_apply (hasDerivAt_const (0 : ℝ) u)
  have bq := (hasDerivAt_const (0 : ℝ) b).prodMk hd.self_of_nhds
  have kj := (sm.2.1.differentiableAt (by simp)).hasFDerivAt
  have kp := (sm.2.2.differentiableAt (by simp)).hasFDerivAt
  have eq := hi.self_of_nhds
  rw [← eq] at kj kp
  have aj := (inverseD e d).clm_apply ((kj.comp_hasDerivAt 0 bq).clm_apply dt)
  have ap := (kp.comp_hasDerivAt 0 bq).clm_apply dt
  simp only [Function.comp_apply,eq,e,Ring.inverse_one,one_apply_eq_self,
    map_zero,add_zero,neg_apply] at aj ap
  exact aj.prodMk ap

theorem realizes [FiniteDimensional ℝ E] [T2Space P] [CompactSpace S]
    [Group G] [TopologicalSpace G] {κ η : Type*} {D : Charts S (Fin 2 → ℝ) κ}
    {H : Charts G Z η} (pr : Principal A D H)
    (h : HolomorphicPair A F U K J Φ) (hb : b ∈ U)
    (w : Values A Z) (hw : w ∈ LinearMap.range (orbitMap A J Φ b)) :
    ∃ X r ψ φ, Field A X ∧ BundleFlow A X r ψ φ ∧ SmoothIsotopy D r φ ∧
      ∀ i (x : (A.c i).target) u, HasDerivAt
        (pullPair (J i) (Φ i) b x.val (inChart A ψ i) u) (w i x u) 0 := by
  obtain ⟨X,rfl⟩ := hw
  have hx : Field A X.val := X.property
  obtain ⟨r,ψ,φ,flow⟩ := bundleFlow hx
  exact ⟨_,r,ψ,φ,hx,flow,smoothDescent pr flow,derivative h hb X flow⟩

/-- Conversely every such infinitesimal pullback lies in the range. -/
theorem of_flow [FiniteDimensional ℝ E] (h : HolomorphicPair A F U K J Φ) (hb : b ∈ U)
    {X : ι → E → E} (hx : Field A X) {r : ℝ} {ψ : ℝ → P → P} {φ : ℝ → S → S}
    (flow : BundleFlow A X r ψ φ) {w : Values A Z}
    (hw : ∀ i (x : (A.c i).target) u, HasDerivAt
      (pullPair (J i) (Φ i) b x.val (inChart A ψ i) u) (w i x u) 0) :
    w ∈ LinearMap.range (orbitMap A J Φ b) := by
  refine ⟨⟨X,hx⟩,?_⟩
  funext i x u
  exact (derivative h hb ⟨X,hx⟩ flow i x u).unique (hw i x u)

/-- The actual orbit map takes the horizontal field of the submersion
coordinates to the negative Cauchy–Riemann defect in every chart. -/
theorem defect_eq [FiniteDimensional ℝ E] [T2Space P] [CompactSpace S]
    (h : HolomorphicPair A F U K J Φ) (hb : b ∈ U) (v : B) :
    orbitMap A J Φ b ⟨orbitField K b v,induced h hb v⟩ =
      I A J b (speed A J Φ b v) - speed A J Φ b (Complex.I • v) := by
  let X : fields A := ⟨orbitField K b v,induced h hb v⟩
  obtain ⟨r,ψ,φ,hf⟩ := bundleFlow (induced h hb v)
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  funext i x u
  have hd := derivative h hb X hf i x u
  obtain ⟨sm,hi,hsol⟩ := inChart_flow hf x.property
  obtain ⟨C,_⟩ := h.coordinates b hb i x.val x.property
  have hJ := h.smooth b hb i x.val x.property
  have he := pairVariation (C.toAdapted v) (fieldD X i x)
    (hJ.2.1.differentiableAt (by simp)) (hJ.2.2.differentiableAt (by simp)) _ sm hi hsol u
  have et := hd.unique he
  have hdef : defect (J i) (Φ i) b x.val v u =
      speed A J Φ b (Complex.I • v) i x u - I A J b (speed A J Φ b v) i x u := rfl
  rw [hdef,neg_sub] at et
  exact et

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TensorJet
end
