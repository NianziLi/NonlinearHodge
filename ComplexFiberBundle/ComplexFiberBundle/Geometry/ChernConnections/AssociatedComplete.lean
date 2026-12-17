import ComplexFiberBundle.Geometry.ChernConnections.PrincipalChernData

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold NNReal
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Lemma426

namespace ComplexFiberBundle.Geometry.ChernConnections.Assoc423

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace Integration

private theorem neighborhoodSolution
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    {W : ℝ → U → U} {a : ℝ} {z₀ : U}
    (hw : ContDiffAt ℝ 1 (Function.uncurry W) (a,z₀)) :
    ∃ z : ℝ → U, z a = z₀ ∧ ∀ᶠ t in 𝓝 a, HasDerivAt z (W t (z t)) t := by
  have localLip : ∃ K : ℝ≥0, ∃ N ∈ 𝓝 (a,z₀),
      LipschitzOnWith K (Function.uncurry W) N := by
    apply hw.exists_lipschitzOnWith
  obtain ⟨K,N,hN,hK⟩ := localLip
  let L : ℝ≥0 := ⟨‖W a z₀‖ + 1, add_nonneg (norm_nonneg _) zero_le_one⟩
  have hL : ‖Function.uncurry W (a,z₀)‖ < (L : ℝ) :=
    lt_add_of_pos_right _ zero_lt_one
  have hLp : 0 < (L : ℝ) := lt_of_le_of_lt (norm_nonneg _) hL
  have near : {q : ℝ × U | ‖Function.uncurry W q‖ < (L : ℝ)} ∈ 𝓝 (a,z₀) :=
    hw.continuousAt.norm (Iio_mem_nhds hL)
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hN near)
  let d := min r (r / (L : ℝ))
  have hd : 0 < d := lt_min hr (div_pos hr hLp)
  have hdr : d ≤ r := min_le_left _ _
  let R : ℝ≥0 := ⟨r,hr.le⟩
  have hscale : (L : ℝ) * d ≤ (R : ℝ) := by
    change (L : ℝ) * d ≤ r
    rw [mul_comm]
    exact (le_div_iff₀ hLp).mp (min_le_right _ _)
  let τ : Icc (a-d) (a+d) := ⟨a,by constructor <;> linarith only [hd]⟩
  have inside (t : ℝ) (ht : t ∈ Icc (a-d) (a+d)) (x : U)
      (hx : x ∈ Metric.closedBall z₀ r) :
      (t,x) ∈ N ∩ {q : ℝ × U | ‖Function.uncurry W q‖ < (L : ℝ)} := by
    apply hball
    change dist (t,x) (a,z₀) ≤ r
    rw [Prod.dist_eq, max_le_iff]
    refine ⟨?_,hx⟩
    change dist t a ≤ r
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith only [ht.1,ht.2,hdr]
  have lip (t : ℝ) (ht : t ∈ Icc (a-d) (a+d)) :
      LipschitzOnWith K (W t) (Metric.closedBall z₀ r) := by
    intro x hx y hy
    have hxy := hK (inside t ht x hx).1 (inside t ht y hy).1
    simpa [Prod.edist_eq] using hxy
  have ct (x : U) (hx : x ∈ Metric.closedBall z₀ r) :
      ContinuousOn (fun t => W t x) (Icc (a-d) (a+d)) := by
    have hc : ContinuousOn (fun t : ℝ => (t,x)) (Icc (a-d) (a+d)) :=
      (continuous_id.prodMk continuous_const).continuousOn
    exact hK.continuousOn.comp hc (fun t ht => (inside t ht x hx).1)
  have bd (t : ℝ) (ht : t ∈ Icc (a-d) (a+d)) (x : U)
      (hx : x ∈ Metric.closedBall z₀ r) : ‖W t x‖ ≤ (L : ℝ) :=
    le_of_lt (inside t ht x hx).2
  have e₁ : a+d-a = d := by linarith
  have e₂ : a-(a-d) = d := by linarith
  have pic : IsPicardLindelof W τ z₀ R 0 L K := by
    refine ⟨lip,ct,bd,?_⟩
    simpa [τ,e₁,e₂] using hscale
  obtain ⟨z,hz,hz'⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨z,hz,?_⟩
  filter_upwards [Ioo_mem_nhds (sub_lt_self a hd) (lt_add_of_pos_right a hd)] with t ht
  exact (hz' t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private theorem patchInterval
    {E P S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [ChartedSpace E P]
    (pr : P → S) (γ : ℝ → S) (v : ℝ → P → ℝ →L[ℝ] E)
    (loc : ∀ a ∈ unitInterval, ∃ d : ℝ, 0 < d ∧
      ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 1 → a-d < l → r < a+d →
        ∀ p : P, pr p = γ l →
          ProperHorizontalLift.LiftTo (I := 𝓘(ℝ,E)) pr γ v l r p)
    (p : P) (hp : pr p = γ 0) :
    ProperHorizontalLift.LiftTo (I := 𝓘(ℝ,E)) pr γ v 0 1 p := by
  let R := {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧
    ProperHorizontalLift.LiftTo (I := 𝓘(ℝ,E)) pr γ v 0 t p}
  obtain ⟨d₀,hd₀,start⟩ := loc 0 ⟨le_rfl,zero_le_one⟩
  have zero : 0 ∈ R := by
    refine ⟨le_rfl,zero_le_one,start 0 0 le_rfl le_rfl zero_le_one ?_ ?_ p hp⟩ <;>
      linarith only [hd₀]
  have hn : R.Nonempty := ⟨0,zero⟩
  have hb : BddAbove R := ⟨1,fun _ ht => ht.2.1⟩
  let m := sSup R
  have hm₀ : 0 ≤ m := le_csSup hb zero
  have hm₁ : m ≤ 1 := csSup_le hn (fun _ ht => ht.2.1)
  obtain ⟨d,hd,step⟩ := loc m ⟨hm₀,hm₁⟩
  have prev : ∃ l ∈ R, m-d < l := by
    by_contra h
    have hle : m ≤ m-d :=
      csSup_le hn (fun l hl => le_of_not_gt (fun hlt => h ⟨l,hl,hlt⟩))
    linarith only [hle,hd]
  obtain ⟨l,hl,hlo⟩ := prev
  have hlm : l ≤ m := le_csSup hb hl
  have grow (r : ℝ) (hmr : m ≤ r) (hr : r ≤ 1) (hri : r < m+d) : r ∈ R := by
    have hlr := hlm.trans hmr
    refine ⟨hm₀.trans hmr,hr,?_⟩
    exact ProperHorizontalLift.liftTo_trans (I := 𝓘(ℝ,E)) pr γ v hl.1 hlr hl.2.2
      (step l r hl.1 hlr hr hlo hri)
  by_cases h : 1 < m+d
  · exact (grow 1 hm₁ le_rfl h).2.2
  · have hu : m+d ≤ 1 := le_of_not_gt h
    have hnext := grow (m+d/2) (by linarith only [hd])
      (by linarith only [hd,hu]) (by linarith only [hd])
    have hle : m+d/2 ≤ m := le_csSup hb hnext
    linarith only [hle,hd]

section
variable {M C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [TopologicalSpace M] [ChartedSpace C M]
private theorem sameVelocity {c : ℝ → M} {t : ℝ} {d e : ℝ →L[ℝ] C}
    (hd : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,C) c t d) (he : d 1 = e 1) :
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,C) c t e := by
  have eq : d = e := by
    apply ContinuousLinearMap.ext
    intro r
    calc
      d r = d (r • (1 : ℝ)) := by rw [smul_eq_mul,mul_one]
      _ = r • d 1 := map_smul d r 1
      _ = r • e 1 := by rw [he]
      _ = e (r • (1 : ℝ)) := (map_smul e r 1).symm
      _ = e r := by rw [smul_eq_mul,mul_one]
  rw [← eq]
  exact hd
end

section RealCharts
variable {B T U P S H : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace P] [ChartedSpace T P]
  [TopologicalSpace H] [ChartedSpace U H] [Group H]

private theorem plotDerivative {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : W} {p : W → P} {v : W → T} {r : P → U}
    (h : TangentPlot T W a p v)
    (hr : ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,U) ∞ r (p a))
    (hd : ∀ᶠ z in 𝓝 a, MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,U) r (p z)) :
    ContDiffAt ℝ ∞ (fun z => tangentD ℝ T U r (p z) (v z)) a := by
  obtain ⟨c,hc,he⟩ := h
  let F : W → ℝ → U := fun z t => r (c (z,t))
  have hr' : ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,U) ∞ r (c (a,0)) := by
    rw [he.self_of_nhds.1]
    exact hr
  have hF : ContDiffAt ℝ ∞ (Function.uncurry F) (a,0) := by
    have hm := (contMDiffAt_iff.mp (hr'.comp (a,(0 : ℝ)) hc)).2
    exact hm.contDiffAt (Filter.mem_of_superset Filter.univ_mem (fun w _ => ⟨w,rfl⟩))
  have hs : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (F z) 0) a :=
    ContDiffAt.fderiv (f := F) (g := fun _ => (0 : ℝ)) hF contDiffAt_const (by simp)
  apply (hs.clm_apply (contDiffAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq
  filter_upwards [he,hd] with z hz hdz
  have dr : MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,U) r (c (z,0)) := by rw [hz.1]; exact hdz
  have dh : HasFDerivAt (F z)
      ((tangentD ℝ T U r (c (z,0))).comp (tangentD ℝ ℝ T (fun t => c (z,t)) 0)) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.mp (dr.hasMFDerivAt.comp 0 hz.2.1.hasMFDerivAt)
  rw [dh.fderiv,ContinuousLinearMap.comp_apply,hz.1,hz.2.2]

private theorem curvePlot [IsManifold 𝓘(ℝ,B) ∞ S] (γ : ℝ → S)
    (a : ℝ) (hγ : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,B) ∞ γ a) (u : U)
    (p : ℝ × U → S) (h : ∀ᶠ z in 𝓝 (a,u), p z = γ z.1) :
    TangentPlot B (ℝ × U) (a,u) p (fun z => tangentD ℝ ℝ B γ z.1 1) := by
  let add : (ℝ × U) × ℝ → ℝ := fun z => z.1.1 + z.2
  refine ⟨γ ∘ add,?_,?_⟩
  · have hadd : ContMDiffAt ((𝓘(ℝ,ℝ × U)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ add ((a,u),0) := by
      refine contMDiffAt_iff.mpr ⟨?_,?_⟩
      · exact (continuous_fst.fst.add continuous_snd).continuousAt
      · exact (show ContDiffAt ℝ ∞ add ((a,u),0) from
          contDiffAt_fst.fst.add contDiffAt_snd).contDiffWithinAt
    have he : add ((a,u),0) = a := add_zero _
    exact (show ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,B) ∞ γ (add ((a,u),0)) from
      by rw [he];exact hγ).comp _ hadd
  have near := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hγ.of_le (m := 1) (by simp))
  filter_upwards [h, (continuousAt_fst (p := (a,u))).eventually near] with z hp hd
  let l := fun t : ℝ => z.1 + t
  have hl : HasFDerivAt l (ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_add z.1
  have eq : l 0 = z.1 := add_zero _
  have hg : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,B) γ (l 0) := by
    rw [eq]
    exact hd.mdifferentiableAt (by simp)
  have dg := hg.hasMFDerivAt.comp 0 (hasMFDerivAt_iff_hasFDerivAt.mpr hl)
  refine ⟨(congrArg γ eq).trans hp.symm,dg.mdifferentiableAt,?_⟩
  change tangentD ℝ ℝ B (γ ∘ l) 0 1 = _
  have d : tangentD ℝ ℝ B (γ ∘ l) 0 1 = tangentD ℝ ℝ B γ (l 0) 1 :=
    congrArg (fun L : ℝ →L[ℝ] B => L 1) dg.mfderiv
  rw [d,eq]

private structure Block (π : PrincipalAtlas ℝ B U T S H P) (b : S) where
  O : Set S
  V : Set U
  op : IsOpen O
  ov : IsOpen V
  cb : b ∈ O
  u : U
  cu : u ∈ V
  mkPoint : S × U → P
  coord : P → U
  mkSmooth : ∀ s ∈ O, ∀ z ∈ V,
    ContMDiffAt ((𝓘(ℝ,B)).prod 𝓘(ℝ,U)) 𝓘(ℝ,T) ∞ mkPoint (s,z)
  coordSmooth : ∀ s ∈ O, ∀ z ∈ V,
    ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,U) ∞ coord (mkPoint (s,z))
  proj : ∀ s ∈ O, ∀ z ∈ V, π.proj (mkPoint (s,z)) = s
  second : ∀ s ∈ O, ∀ z ∈ V, coord (mkPoint (s,z)) = z
  retract : ∀ s ∈ O, ∀ z ∈ V,
    (fun x => mkPoint (π.proj x,coord x)) =ᶠ[𝓝 (mkPoint (s,z))] id

private theorem existsBlock [IsManifold 𝓘(ℝ,U) ∞ H] (π : PrincipalAtlas ℝ B U T S H P) (b : S) :
    Nonempty (Block π b) := by
  obtain ⟨O,σ,τ,op,cb,hσ,hτ⟩ := π.frames b
  let e := chartAt U (1 : H)
  let m : S × U → P := fun p => π.act (σ p.1,e.symm p.2)
  have proj (s : S) (hs : s ∈ O) (z : U) : π.proj (m (s,z)) = s :=
    (π.over _ _).trans (hσ s hs).1
  have act (s : S) (hs : s ∈ O) (z : U) : τ (m (s,z)) = e.symm z :=
    (hσ s hs).2.2 _
  refine ⟨⟨O,e.target,op,e.open_target,cb,e 1,e.map_source (mem_chart_source _ _),
    m,e ∘ τ,?_,?_,fun s hs z _ => proj s hs z,?_,?_⟩⟩
  · intro s hs z hz
    have h₁ : ContMDiffAt ((𝓘(ℝ,B)).prod 𝓘(ℝ,U)) 𝓘(ℝ,B) ∞
        (Prod.fst : S × U → S) (s,z) := contMDiff_fst _
    have h₂ : ContMDiffAt ((𝓘(ℝ,B)).prod 𝓘(ℝ,U)) 𝓘(ℝ,U) ∞
        (Prod.snd : S × U → U) (s,z) := contMDiff_snd _
    have hd : ContMDiffAt 𝓘(ℝ,U) 𝓘(ℝ,U) ∞ e.symm z :=
      (show ContMDiffOn 𝓘(ℝ,U) 𝓘(ℝ,U) ∞ e.symm e.target from
        contMDiffOn_chart_symm).contMDiffAt (e.open_target.mem_nhds hz)
    have he := ((hσ s hs).2.1.comp (s,z) h₁).prodMk (hd.comp (s,z) h₂)
    exact (π.regularAct (σ s,e.symm z)).comp (s,z) he
  · intro s hs z hz
    have ht := (hτ (m (s,z)) (by rw [proj s hs z]; exact hs)).2
    have he : τ (m (s,z)) ∈ e.source := by rw [act s hs z];exact e.map_target hz
    exact ((show ContMDiffOn 𝓘(ℝ,U) 𝓘(ℝ,U) ∞ e e.source from
      contMDiffOn_chart).contMDiffAt (e.open_source.mem_nhds he)).comp (m (s,z)) ht
  · intro s hs z hz
    rw [Function.comp_apply,act s hs z,e.right_inv hz]
  · intro s hs z hz
    have hm : π.proj (m (s,z)) ∈ O := by rw [proj s hs z];exact hs
    have he : τ (m (s,z)) ∈ e.source := by rw [act s hs z];exact e.map_target hz
    filter_upwards [(π.regularProj _).continuousAt.eventually (op.eventually_mem hm),
      (hτ _ hm).2.continuousAt.eventually (e.open_source.eventually_mem he)] with x hx hy
    change π.act (σ (π.proj x),e.symm (e (τ x))) = x
    rw [e.left_inv hy,(hτ x hx).1]

variable {π : PrincipalAtlas ℝ B U T S H P} {b : S}

private theorem recoverVelocity (e : Block π b) {s : S} (hs : s ∈ e.O)
    {z : U} (hz : z ∈ e.V) (v : T) :
    productD ℝ B U T e.mkPoint s z
      (tangentD ℝ T B π.proj (e.mkPoint (s,z)) v,
       tangentD ℝ T U e.coord (e.mkPoint (s,z)) v) = v := by
  let p := e.mkPoint (s,z)
  let J : P → S × U := fun x => (π.proj x,e.coord x)
  have he : J p = (s,z) := Prod.ext (e.proj s hs z hz) (e.second s hs z hz)
  have hd : MDifferentiableAt ((𝓘(ℝ,B)).prod 𝓘(ℝ,U)) 𝓘(ℝ,T) e.mkPoint (J p) := by
    rw [he]
    exact (e.mkSmooth s hs z hz).mdifferentiableAt (by simp)
  have hp := ((π.regularProj p).mdifferentiableAt (by simp)).hasMFDerivAt
  have hc := ((e.coordSmooth s hs z hz).mdifferentiableAt (by simp)).hasMFDerivAt
  have d := hd.hasMFDerivAt.comp p (f := J) (hp.prodMk hc)
  have hide : tangentD ℝ T T (e.mkPoint ∘ J) p = tangentD ℝ T T id p := by
    unfold tangentD
    exact (e.retract s hs z hz).mfderiv_eq
  let D : S × U → (B × U →L[ℝ] T) := fun y => productD ℝ B U T e.mkPoint y.1 y.2
  have eq : tangentD ℝ T T (e.mkPoint ∘ J) p v =
      D (J p) (tangentD ℝ T B π.proj p v,tangentD ℝ T U e.coord p v) :=
    congrArg (fun L : T →L[ℝ] T => L v) d.mfderiv
  rw [hide,he] at eq
  unfold tangentD at eq
  rw [mfderiv_id] at eq
  exact eq.symm

private theorem smoothODE [IsManifold 𝓘(ℝ,B) ∞ S] (γ : ℝ → S)
    (a : ℝ) (hγ : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,B) ∞ γ a) (e : Block π (γ a))
    (L : P → B →L[ℝ] T) (hl : SmoothLift T B π.proj (fun p v => L p v)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × U =>
      let p := e.mkPoint (γ q.1,q.2)
      tangentD ℝ T U e.coord p (L p (tangentD ℝ ℝ B γ q.1 1))) (a,e.u) := by
  let p : ℝ × U → P := fun q => e.mkPoint (γ q.1,q.2)
  have hf : ContMDiffAt 𝓘(ℝ,ℝ × U) 𝓘(ℝ,ℝ) ∞ Prod.fst (a,e.u) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have hg : ContMDiffAt 𝓘(ℝ,ℝ × U) 𝓘(ℝ,U) ∞ Prod.snd (a,e.u) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  have hp : ContMDiffAt 𝓘(ℝ,ℝ × U) 𝓘(ℝ,T) ∞ p (a,e.u) :=
    (e.mkSmooth _ e.cb _ e.cu).comp (a,e.u) ((hγ.comp _ hf).prodMk hg)
  have h₁ := (hγ.comp _ hf).continuousAt.eventually (e.op.eventually_mem e.cb)
  have h₂ := hg.continuousAt.eventually (e.ov.eventually_mem e.cu)
  have hv := curvePlot γ a hγ e.u (π.proj ∘ p) (by
    filter_upwards [h₁,h₂] with z hs hz
    exact e.proj (γ z.1) hs z.2 hz)
  refine plotDerivative (hl (ℝ × U) (ℝ × U) (a,e.u) p _ hp hv)
    (e.coordSmooth _ e.cb _ e.cu) ?_
  filter_upwards [h₁,h₂] with z hs hz
  exact (e.coordSmooth (γ z.1) hs z.2 hz).mdifferentiableAt (by simp)

private theorem localPath [CompleteSpace U] [IsManifold 𝓘(ℝ,B) ∞ S]
    [IsManifold 𝓘(ℝ,U) ∞ H] (γ : ℝ → S)
    (a : ℝ) (hγ : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,B) ∞ γ a)
    (L : P → B →L[ℝ] T) (hl : SmoothLift T B π.proj (fun p v => L p v))
    (sp : ∀ p v, tangentD ℝ T B π.proj p (L p v) = v) :
    ∃ c : ℝ → P, ∀ᶠ t in 𝓝 a, π.proj (c t) = γ t ∧
      HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,T) c t ((L (c t)).comp (tangentD ℝ ℝ B γ t)) := by
  obtain ⟨e⟩ := existsBlock π (γ a)
  let W : ℝ → U → U := fun t u =>
    let p := e.mkPoint (γ t,u)
    tangentD ℝ T U e.coord p (L p (tangentD ℝ ℝ B γ t 1))
  have hs : ContDiffAt ℝ 1 (Function.uncurry W) (a,e.u) :=
    (smoothODE γ a hγ e L hl).of_le (by simp)
  obtain ⟨z,hz,hder⟩ := neighborhoodSolution hs
  have h₁ := hγ.continuousAt.eventually (e.op.eventually_mem e.cb)
  have h₂ := hder.self_of_nhds.continuousAt.eventually
    (e.ov.eventually_mem (show z a ∈ e.V from hz.symm ▸ e.cu))
  have near := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hγ.of_le (m := 1) (by simp))
  let c := fun t => e.mkPoint (γ t,z t)
  refine ⟨c,?_⟩
  filter_upwards [h₁,h₂,hder,near] with t ht hu hz' hγ'
  have dg := (hγ'.mdifferentiableAt (by simp)).hasMFDerivAt
  have dv := hasMFDerivAt_iff_hasFDerivAt.mpr hz'.hasFDerivAt
  have dm := ((e.mkSmooth (γ t) ht (z t) hu).mdifferentiableAt (by simp)).hasMFDerivAt
  refine ⟨e.proj _ ht _ hu,sameVelocity (c := c) (dm.comp t (dg.prodMk dv)) ?_⟩
  let v := tangentD ℝ ℝ B γ t 1
  change productD ℝ B U T e.mkPoint (γ t) (z t) (v,(1 : ℝ) • W t (z t)) = L (c t) v
  rw [one_smul]
  have h := recoverVelocity e ht hu (L (c t) v)
  rw [sp] at h
  exact h

private theorem globalPath [CompleteSpace U] [IsManifold 𝓘(ℝ,B) ∞ S]
    [IsManifold 𝓘(ℝ,U) ∞ H] (π : PrincipalAtlas ℝ B U T S H P)
    (L : P → B →L[ℝ] T) (hl : SmoothLift T B π.proj (fun p v => L p v))
    (sp : ∀ p v, tangentD ℝ T B π.proj p (L p v) = v)
    (inv : ∀ (g : H) (p : P) (v : B),
      tangentD ℝ T T (fun q => π.act (q,g)) p (L p v) = L (π.act (p,g)) v)
    (γ : ℝ → S) (smooth : ∀ t ∈ unitInterval, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,B) ∞ γ t)
    (p : P) (hp : π.proj p = γ 0) :
    ProperHorizontalLift.LiftTo (I := 𝓘(ℝ,T)) π.proj γ
      (fun t r => (L r).comp (tangentD ℝ ℝ B γ t)) 0 1 p := by
  refine patchInterval (E := T) π.proj γ
    (fun t r => (L r).comp (tangentD ℝ ℝ B γ t)) ?_ p hp
  intro a ha
  obtain ⟨c,hc⟩ := localPath (π := π) γ a (smooth a ha) L hl sp
  obtain ⟨d,hd,hdc⟩ := Metric.mem_nhds_iff.mp hc
  refine ⟨d,hd,?_⟩
  intro l r hl₀ hlr hr hlo hhi y hy
  have seg (t : ℝ) (ht : t ∈ Icc l r) :
      π.proj (c t) = γ t ∧ HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,T) c t
        ((L (c t)).comp (tangentD ℝ ℝ B γ t)) := by
    have hm : t ∈ Metric.ball a d := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith only [ht.1,ht.2,hlo,hhi]
    exact hdc hm
  obtain ⟨g,hg,_⟩ := π.torsor (c l) y ((seg l ⟨le_rfl,hlr⟩).1.trans hy.symm)
  let R : P → P := fun q => π.act (q,g)
  refine ⟨R ∘ c,hg,?_⟩
  intro t ht
  obtain ⟨he,dt⟩ := seg t ht
  refine ⟨(π.over (c t) g).trans he,?_⟩
  have dr : MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,T) R (c t) :=
    (((π.regularAct (c t,g)).comp (c t)
      (contMDiffAt_id.prodMk (contMDiffAt_const (c := g)))).mdifferentiableAt (by simp))
  have dt' : HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,T) c (Icc l r) t
      ((L (c t)).comp (tangentD ℝ ℝ B γ t)) := dt.hasMFDerivWithinAt
  apply (dr.hasMFDerivAt.comp_hasMFDerivWithinAt t dt').congr_mfderiv
  exact ContinuousLinearMap.ext fun w => inv g (c t) (tangentD ℝ ℝ B γ t w)

end RealCharts

section ComplexAtlas
variable {B T U P S H : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace P] [ChartedSpace T P]
  [TopologicalSpace H] [ChartedSpace U H] [Group H]

private theorem underlying {f : P → S} {p : P}
    (h : ContMDiffAt 𝓘(ℂ,T) 𝓘(ℂ,B) ∞ f p) :
    ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,B) ∞ f p := by
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1,h.2.restrict_scalars ℝ⟩

private theorem underlyingD {f : P → S} {p : P}
    (h : MDifferentiableAt 𝓘(ℂ,T) 𝓘(ℂ,B) f p) (v : T) :
    tangentD ℝ T B f p v = tangentD ℂ T B f p v := by
  have hr : HasMFDerivAt 𝓘(ℝ,T) 𝓘(ℝ,B) f p ((tangentD ℂ T B f p).restrictScalars ℝ) :=
    ⟨h.hasMFDerivAt.1,h.hasMFDerivAt.2.restrictScalars ℝ⟩
  exact congrArg (fun L : T →L[ℝ] B => L v) hr.mfderiv

private def underlyingAtlas (π : PrincipalAtlas ℂ B U T S H P) :
    PrincipalAtlas ℝ B U T S H P where
  proj := π.proj
  act := π.act
  regularProj x := underlying (π.regularProj x)
  regularAct x := by
    have h := π.regularAct x
    rw [contMDiffAt_iff] at h ⊢
    exact ⟨h.1,h.2.restrict_scalars ℝ⟩
  rightOne := π.rightOne
  rightMul := π.rightMul
  over := π.over
  torsor := π.torsor
  frames := by
    intro s
    obtain ⟨O,σ,τ,ho,hs,hσ,hτ⟩ := π.frames s
    exact ⟨O,σ,τ,ho,hs,fun z hz => ⟨(hσ z hz).1,underlying (hσ z hz).2.1,(hσ z hz).2.2⟩,
      fun p hp => ⟨(hτ p hp).1,underlying (hτ p hp).2⟩⟩

theorem principalLift [CompleteSpace U] [IsManifold 𝓘(ℝ,B) ∞ S]
    [IsManifold 𝓘(ℝ,U) ∞ H] {π : PrincipalAtlas ℂ B U T S H P}
    (A : PrincipalConnection π) (γ : ℝ → S)
    (smooth : ∀ t ∈ unitInterval, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,B) ∞ γ t)
    (p : P) (hp : π.proj p = γ 0) :
    ProperHorizontalLift.LiftTo (I := 𝓘(ℝ,T)) π.proj γ
      (fun t r => ((A.horizontal r).restrictScalars ℝ).comp (tangentD ℝ ℝ B γ t)) 0 1 p := by
  refine globalPath (underlyingAtlas π) (fun r => (A.horizontal r).restrictScalars ℝ)
    A.smoothHorizontal ?_ ?_ γ smooth p hp
  · intro r v
    exact (underlyingD ((π.regularProj r).mdifferentiableAt (by simp)) _).trans (A.splits r v)
  · intro g r v
    have h : MDifferentiableAt 𝓘(ℂ,T) 𝓘(ℂ,T) (fun t : P => π.act (t,g)) r :=
      ((π.regularAct (r,g)).comp r
        (contMDiffAt_id.prodMk (contMDiffAt_const (c := g)))).mdifferentiableAt (by simp)
    exact (underlyingD h _).trans (A.invariant g r v)

end ComplexAtlas
end Integration

variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}

def associatedReal (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (A : PrincipalConnection π) (x : X.carrier) : S.model →L[ℝ] X.model :=
  LinearMap.toContinuousLinearMap
    ((show S.model →ₗ[ℂ] X.model from (associatedFamily Q A x).val).restrictScalars ℝ)

theorem associatedComplete (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (A : PrincipalConnection π) (γ : ℝ → S.carrier)
    (smooth : ∀ t ∈ unitInterval, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,S.model) ∞ γ t)
    (x₀ : X.carrier) (hx₀ : Q.f x₀ = γ 0) :
    ProperHorizontalLift.LiftTo (I := 𝓘(ℝ,X.model)) Q.f γ
      (fun t x => (associatedReal Q A x).comp (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,S.model) γ t)) 0 1 x₀ := by
  have hbaseR : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
  have hgroupR : IsManifold 𝓘(ℝ,H.model) ∞ H.carrier := Submersion.underlyingRealManifold
  obtain ⟨p,y,_,_,hsec⟩ := Q.sections x₀
  let y₀ := y x₀
  let p₀ := p x₀
  have hrep : Q.q (p₀,y₀) = x₀ := hsec.self_of_nhds
  have hp₀ : π.proj p₀ = γ 0 :=
    (Q.over p₀ y₀).symm.trans ((congrArg Q.f hrep).trans hx₀)
  obtain ⟨c,hc,hor⟩ := Integration.principalLift A γ smooth p₀ hp₀
  let qy : P.carrier → X.carrier := fun r => Q.q (r,y₀)
  refine ⟨qy ∘ c,(congrArg qy hc).trans hrep,?_⟩
  intro t ht
  obtain ⟨proj,deriv⟩ := hor t ht
  refine ⟨(Q.over (c t) y₀).trans proj,?_⟩
  have dq : MDifferentiableAt 𝓘(ℝ,P.model) 𝓘(ℝ,X.model) qy (c t) :=
    ((Q.smoothQ (c t,y₀)).comp (c t)
      (contMDiffAt_id.prodMk (contMDiffAt_const (c := y₀)))).mdifferentiableAt (by simp)
  apply (dq.hasMFDerivAt.comp_hasMFDerivWithinAt t deriv).congr_mfderiv
  exact ContinuousLinearMap.ext fun u =>
    ((smoothAssociated Q A).property.2 (c t) y₀ (tangentD ℝ ℝ S.model γ t u)).symm

end ComplexFiberBundle.Geometry.ChernConnections.Assoc423

end
