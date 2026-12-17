import ComplexFiberBundle.Geometry.Energy.OrbitNormalization

/-!
Li–Sheng, Joint moduli spaces of stable Higgs bundles, Lemma 6.28.
Conjugating the infinitesimal stabilizer transports the kernel of the
orbit differential. In the normalized slice all orbit derivatives vanish.
-/

noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold

namespace ComplexFiberBundle.Geometry.Energy.GaugeVariation

set_option maxHeartbeats 2700000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
  {ι : Type*}

theorem inverseChartSmooth {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X] {a : X} {z : E} (hz : z ∈ (chartAt E a).target) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E a).symm z := by
  have h : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞
      (chartAt E a).symm (chartAt E a).target :=
    contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) a)
  exact (h z hz).contMDiffAt ((chartAt E a).open_target.mem_nhds hz)

theorem readChart {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X] {a : X} {f : W → X} {z : W}
    (hf : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ f z)
    (hm : f z ∈ (chartAt E a).source) :
    ContDiffAt ℝ ∞ (fun y => chartAt E a (f y)) z := by
  have h : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞
      (extChartAt 𝓘(ℝ,E) a) (chartAt E a).source := contMDiffOn_extChartAt
  have hc := (h (f z) hm).contMDiffAt ((chartAt E a).open_source.mem_nhds hm)
  exact contMDiffAt_iff_contDiffAt.mp (hc.comp z hf)

abbrev unitChart (E : Type*) [NormedAddCommGroup E]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G] :=
  chartAt E (1 : G)

def conjBy (b k : G) := b * k * b⁻¹

theorem conjBy_one (k : G) : conjBy 1 k = k := by simp [conjBy]

theorem conjBy_mul (b d k : G) : conjBy (b*d) k = conjBy b (conjBy d k) := by
  unfold conjBy
  group

theorem smoothConj {f g : W → G} {z : W}
    (hf : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ f z)
    (hg : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ g z) :
    ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ (fun y => conjBy (f y) (g y)) z :=
  (hf.mul hg).mul hf.inv

theorem chartAtOne {f : W → G} {z : W}
    (hf : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ f z) (he : f z = 1) :
    ContDiffAt ℝ ∞ (fun y => unitChart E G (f y)) z := by
  apply readChart (a := (1 : G)) hf
  rw [he]
  exact mem_chart_source E _

def shift (c : OpenPartialHomeomorph G E) (l r : G) (x : E) :=
  c (l * c.symm x * r)

theorem shiftSmooth (l r : G) (x : E)
    (hx : x ∈ (unitChart E G).target)
    (hm : l * (unitChart E G).symm x * r ∈ (unitChart E G).source) :
    ContDiffAt ℝ ∞ (shift (unitChart E G) l r) x := by
  have hl : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun _ : E => l) x := contMDiffAt_const
  have hr : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun _ : E => r) x := contMDiffAt_const
  exact readChart (a := (1 : G)) ((hl.mul (inverseChartSmooth hx)).mul hr) hm

def entry (c : OpenPartialHomeomorph G E) (k : G) (x : E) :=
  c (conjBy (c.symm x) k * k⁻¹)

def tuple (c : OpenPartialHomeomorph G E) (h : ι → G) (b : G) (i : ι) :=
  c (conjBy b (h i) * (h i)⁻¹)

def InChart (c : OpenPartialHomeomorph G E) (h : ι → G) (b : G) : Prop :=
  ∀ i, conjBy b (h i) * (h i)⁻¹ ∈ c.source

def moved (c : OpenPartialHomeomorph G E) (h : ι → G)
    (p : E × (ι → E)) (i : ι) :=
  conjBy (c.symm p.1) (c.symm (p.2 i) * h i) * (h i)⁻¹

def tupleAction (c : OpenPartialHomeomorph G E) (h : ι → G)
    (p : E × (ι → E)) (i : ι) := c (moved c h p i)

variable [Fintype ι]

def baseD (c : OpenPartialHomeomorph G E) (h : ι → G) :=
  fderiv ℝ (fun x => tuple c h (c.symm x)) (c 1)

def Detects (c : OpenPartialHomeomorph G E) (h : ι → G) (k : G) : Prop :=
  ∀ v, baseD c h v = 0 → fderiv ℝ (entry c k) (c 1) v = 0

theorem chartTupleNear (f : W → ι → G) (z : W)
    (h₀ : ∀ i, f z i = 1)
    (hs : ∀ᶠ w in 𝓝 z, ∀ i, ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞
      (fun x => f x i) w) :
    ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (fun x i => unitChart E G (f x i)) w ∧
      ∀ i, f w i ∈ (unitChart E G).source := by
  let c := unitChart E G
  have hm : ∀ᶠ w in 𝓝 z, ∀ i, f w i ∈ c.source := by
    rw [eventually_all]
    intro i
    have h : f z i ∈ c.source := by rw [h₀]; exact mem_chart_source E _
    exact (hs.self_of_nhds i).continuousAt.preimage_mem_nhds (c.open_source.mem_nhds h)
  filter_upwards [hs,hm] with w hw hm'
  refine ⟨contDiffAt_pi.mpr ?_,hm'⟩
  intro i
  exact readChart (a := (1 : G)) (hw i) (hm' i)

theorem actionRegular (h : ι → G) :
    ∀ᶠ p in 𝓝 (unitChart E G 1,fun _ : ι => unitChart E G 1),
      ContDiffAt ℝ ∞ (tupleAction (unitChart E G) h) p ∧
      ∀ i, moved (unitChart E G) h p i ∈ (unitChart E G).source := by
  let c := unitChart E G
  let u := c (1 : G)
  let z := (u,fun _ : ι => u)
  have hc : (1 : G) ∈ c.source := mem_chart_source E _
  have hu : c.symm u = 1 := c.left_inv hc
  have h₀ (i : ι) : moved c h z i = 1 := by
    change conjBy (c.symm u) (c.symm u * h i) * (h i)⁻¹ = 1
    rw [hu,one_mul,conjBy_one,mul_inv_cancel]
  apply chartTupleNear (E := E) (moved c h) z h₀
  rw [eventually_all]
  intro i
  let L := ContinuousLinearMap.fst ℝ E (ι → E)
  let R : (E × (ι → E)) →L[ℝ] E :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ E (ι → E))
  have hl : ∀ᶠ p in 𝓝 z, L p ∈ c.target :=
    L.continuous.continuousAt.preimage_mem_nhds
      (c.open_target.mem_nhds (show L z ∈ c.target from c.map_source hc))
  have hr : ∀ᶠ p in 𝓝 z, R p ∈ c.target :=
    R.continuous.continuousAt.preimage_mem_nhds
      (c.open_target.mem_nhds (show R z ∈ c.target from c.map_source hc))
  filter_upwards [hl,hr] with p hp hq
  have hL : ContMDiffAt 𝓘(ℝ,E × (ι → E)) 𝓘(ℝ,E) ∞
      (fun w => c.symm (L w)) p :=
    (inverseChartSmooth hp).comp p (contMDiffAt_iff_contDiffAt.mpr L.contDiff.contDiffAt)
  have hR : ContMDiffAt 𝓘(ℝ,E × (ι → E)) 𝓘(ℝ,E) ∞
      (fun w => c.symm (R w)) p :=
    (inverseChartSmooth hq).comp p (contMDiffAt_iff_contDiffAt.mpr R.contDiff.contDiffAt)
  have hk : ContMDiffAt 𝓘(ℝ,E × (ι → E)) 𝓘(ℝ,E) ∞
      (fun _ => h i) p := contMDiffAt_const
  exact (smoothConj hL (hR.mul hk)).mul hk.inv

theorem actionAtBase (h : ι → G) :
    fderiv ℝ (fun x => tupleAction (unitChart E G) h
      (x,fun _ : ι => unitChart E G 1)) (unitChart E G 1) =
      baseD (unitChart E G) h := by
  let c := unitChart E G
  have hc : c.symm (c 1) = 1 := c.left_inv (mem_chart_source E _)
  have he : (fun x => tupleAction c h (x,fun _ : ι => c 1)) =
      (fun x => tuple c h (c.symm x)) := by
    funext x i
    simp only [tupleAction,moved,tuple,hc,one_mul]
  exact congrArg (fun f => fderiv ℝ f (c 1)) he

private theorem tupleSmooth (h : ι → G) {f : W → G} {z : W}
    (hf : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ f z)
    (hm : InChart (unitChart E G) h (f z)) :
    ContDiffAt ℝ ∞ (fun w => tuple (unitChart E G) h (f w)) z := by
  apply contDiffAt_pi.mpr
  intro i
  have hk : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ (fun _ => h i) z := contMDiffAt_const
  exact readChart (a := (1 : G)) ((smoothConj hf hk).mul hk.inv) (hm i)

private theorem component {f : E → ι → E} {u : E}
    (hf : DifferentiableAt ℝ f u) (i : ι) (v : E) :
    fderiv ℝ (fun x => f x i) u v = fderiv ℝ f u v i := by
  let L : (ι → E) →L[ℝ] E := ContinuousLinearMap.proj i
  have hd : HasFDerivAt (fun x => f x i) (L.comp (fderiv ℝ f u)) u :=
    L.hasFDerivAt.comp u hf.hasFDerivAt
  exact congrArg (fun A : E →L[ℝ] E => A v) hd.fderiv

theorem baseApply (h : ι → G) (i : ι) (v : E) :
    baseD (unitChart E G) h v i =
      fderiv ℝ (entry (unitChart E G) (h i)) (unitChart E G 1) v := by
  let c := unitChart E G
  have hc : (1 : G) ∈ c.source := mem_chart_source E _
  have hm : InChart c h (c.symm (c 1)) := by
    intro j
    rw [c.left_inv hc,conjBy_one,mul_inv_cancel]
    exact hc
  have hf := tupleSmooth h (inverseChartSmooth (c.map_source hc)) hm
  exact (component (hf.differentiableAt (by simp)) i v).symm

private theorem translatedEntry (b k a : G)
    (hm : conjBy b k * a⁻¹ ∈ (unitChart E G).source) :
    let c := unitChart E G
    let f := fun x => c (conjBy (b * c.symm x) k * a⁻¹)
    DifferentiableAt ℝ f (c 1) ∧ ∀ v,
      fderiv ℝ (entry c k) (c 1) v = 0 → fderiv ℝ f (c 1) v = 0 := by
  let c := unitChart E G
  let u := c (1 : G)
  let r := k * b⁻¹ * a⁻¹
  let f (x : E) := c (conjBy (b * c.symm x) k * a⁻¹)
  have hc : (1 : G) ∈ c.source := mem_chart_source E _
  have hu : c.symm u = 1 := c.left_inv hc
  have hk : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun _ : E => k) u := contMDiffAt_const
  have hs := inverseChartSmooth (c.map_source hc)
  have hraw : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞
      (fun x => conjBy (c.symm x) k * k⁻¹) u := (smoothConj hs hk).mul hk.inv
  have he : conjBy (c.symm u) k * k⁻¹ = 1 := by
    rw [hu,conjBy_one,mul_inv_cancel]
  have hd : ContDiffAt ℝ ∞ (entry c k) u := chartAtOne hraw he
  have h₀ : entry c k u = u := congrArg c he
  have hr : b * c.symm u * r ∈ c.source := by
    have eq : b * c.symm u * r = conjBy b k * a⁻¹ := by
      rw [hu]
      unfold r conjBy
      group
    rw [eq]
    exact hm
  have hg := shiftSmooth b r u (c.map_source hc) hr
  have ha : conjBy (c.symm u) k * k⁻¹ ∈ c.source := he.symm ▸ hc
  have hn : ∀ᶠ x in 𝓝 u, conjBy (c.symm x) k * k⁻¹ ∈ c.source :=
    hraw.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds ha)
  have eq : f =ᶠ[𝓝 u] shift c b r ∘ entry c k := by
    filter_upwards [hn] with x hx
    change c (conjBy (b * c.symm x) k * a⁻¹) =
      c (b * c.symm (c (conjBy (c.symm x) k * k⁻¹)) * r)
    rw [c.left_inv hx]
    apply congrArg (fun z : G => c z)
    unfold r conjBy
    group
  obtain ⟨hf,df⟩ := chainAt (hd.differentiableAt (by simp)) h₀
    (hg.differentiableAt (by simp)) eq
  refine ⟨hf,?_⟩
  intro v hv
  rw [df,hv,map_zero]

private theorem conjugationInjective (b : G) :
    let c := unitChart E G
    let j := shift c b b⁻¹
    DifferentiableAt ℝ j (c 1) ∧ Function.Injective (fderiv ℝ j (c 1)) := by
  let c := unitChart E G
  let u := c (1 : G)
  let j := shift c b b⁻¹
  let l := shift c b⁻¹ b
  have hc : (1 : G) ∈ c.source := mem_chart_source E _
  have hu : c.symm u = 1 := c.left_inv hc
  have h₁ : b * c.symm u * b⁻¹ ∈ c.source := by
    rw [hu,mul_one,mul_inv_cancel]
    exact hc
  have h₂ : b⁻¹ * c.symm u * b ∈ c.source := by
    rw [hu,mul_one,inv_mul_cancel]
    exact hc
  have hj : DifferentiableAt ℝ j u :=
    (shiftSmooth b b⁻¹ u (c.map_source hc) h₁).differentiableAt (by simp)
  have hl : DifferentiableAt ℝ l u :=
    (shiftSmooth b⁻¹ b u (c.map_source hc) h₂).differentiableAt (by simp)
  have hj₀ : j u = u := by
    change c (b * c.symm u * b⁻¹) = c 1
    rw [hu,mul_one,mul_inv_cancel]
  have hct : ContinuousAt (fun x => b * c.symm x * b⁻¹) u :=
    (continuousAt_const.mul (c.symm.continuousAt (c.map_source hc))).mul continuousAt_const
  have hn : ∀ᶠ x in 𝓝 u, b * c.symm x * b⁻¹ ∈ c.source :=
    hct.preimage_mem_nhds (c.open_source.mem_nhds h₁)
  have he : id =ᶠ[𝓝 u] l ∘ j := by
    filter_upwards [hn,c.open_target.mem_nhds (c.map_source hc)] with x hx ht
    change x = c (b⁻¹ * c.symm (c (b * c.symm x * b⁻¹)) * b)
    rw [c.left_inv hx]
    have e : b⁻¹ * (b * c.symm x * b⁻¹) * b = c.symm x := by group
    rw [e,c.right_inv ht]
  obtain ⟨_,hd⟩ := chainAt hj hj₀ hl he
  have hid : HasFDerivAt id (ContinuousLinearMap.id ℝ E) u := hasFDerivAt_id u
  have hleft : Function.LeftInverse (fderiv ℝ l u) (fderiv ℝ j u) := by
    intro v
    have h := hd v
    rw [hid.fderiv] at h
    exact h.symm
  exact ⟨hj,hleft.injective⟩

variable [FiniteDimensional ℝ E]

private theorem projectedKernel (h : ι → G) (b : G)
    (π : (ι → E) →L[ℝ] (ι → E))
    (hb : InChart (unitChart E G) h b)
    (hr : SpansAt (baseD (unitChart E G) h) π
      (fun x => tupleAction (unitChart E G) h (x,tuple (unitChart E G) h b))
      (unitChart E G 1)) :
    let c := unitChart E G
    let Y := fun x => tuple c h (b * c.symm x)
    DifferentiableAt ℝ Y (c 1) ∧ ∀ v,
      π (fderiv ℝ Y (c 1) v) = 0 → baseD c h v = 0 := by
  let c := unitChart E G
  let u := c (1 : G)
  let A (x : E) := tupleAction c h (x,tuple c h b)
  let Y (x : E) := tuple c h (b * c.symm x)
  let j := shift c b b⁻¹
  have hc : (1 : G) ∈ c.source := mem_chart_source E _
  have hu : c.symm u = 1 := c.left_inv hc
  have eqA : A = fun x => tuple c h (c.symm x * b) := by
    funext x i
    change c (conjBy (c.symm x) (c.symm (c (conjBy b (h i) * (h i)⁻¹)) * h i) *
      (h i)⁻¹) = c (conjBy (c.symm x * b) (h i) * (h i)⁻¹)
    rw [c.left_inv (hb i),conjBy_mul]
    apply congrArg (fun z : G => c z)
    unfold conjBy
    group
  have hA : DifferentiableAt ℝ A u := by
    rw [eqA]
    have hs := inverseChartSmooth (c.map_source hc)
    have hb' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun _ : E => b) u := contMDiffAt_const
    have hm : InChart c h (c.symm u * b) := by rw [hu,one_mul]; exact hb
    exact (tupleSmooth h (hs.mul hb') hm).differentiableAt (by simp)
  obtain ⟨hj,hji⟩ := conjugationInjective (E := E) b
  have hj₀ : j u = u := by
    change c (b * c.symm u * b⁻¹) = c 1
    rw [hu,mul_one,mul_inv_cancel]
  have hct : ContinuousAt (fun x => b * c.symm x * b⁻¹) u :=
    (continuousAt_const.mul (c.symm.continuousAt (c.map_source hc))).mul continuousAt_const
  have hm : b * c.symm u * b⁻¹ ∈ c.source := by
    rw [hu,mul_one,mul_inv_cancel]
    exact hc
  have he : Y =ᶠ[𝓝 u] A ∘ j := by
    filter_upwards [hct.preimage_mem_nhds (c.open_source.mem_nhds hm)] with x hx
    rw [Function.comp_apply,eqA]
    change tuple c h (b * c.symm x) = tuple c h (c.symm (c (b * c.symm x * b⁻¹)) * b)
    rw [c.left_inv hx]
    exact congrArg (tuple c h) (by group)
  obtain ⟨hY,hYd⟩ := chainAt hj hj₀ hA he
  obtain ⟨L,hL,hD⟩ := hr
  let M := L.comp (fderiv ℝ j u)
  have hi : Function.Injective M := hL.comp hji
  have hM (v : E) : baseD c h (M v) = π (fderiv ℝ Y u v) := by
    rw [hYd]
    exact hD _
  have hk (v : E) (hv : baseD c h v = 0) : baseD c h (M v) = 0 := by
    have hz : fderiv ℝ Y u v = 0 := by
      funext i
      rw [← component hY i v]
      apply (translatedEntry b (h i) (h i) (hb i)).2 v
      exact (baseApply (E := E) h i v).symm.trans (congrFun hv i)
    rw [hM,hz,map_zero]
  refine ⟨hY,fun v hv => kernelReflection (baseD c h) M hi hk v ?_⟩
  rw [hM,hv]

private theorem sliceDerivative (h : ι → G) (k a : G)
    (π : (ι → E) →L[ℝ] (ι → E)) (m : ι → E) (w : E → G) (p : E)
    (hk : Detects (unitChart E G) h k)
    (hw : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ w p)
    (hb : InChart (unitChart E G) h (w p))
    (hr : SpansAt (baseD (unitChart E G) h) π (fun x =>
      tupleAction (unitChart E G) h (x,tuple (unitChart E G) h (w p))) (unitChart E G 1))
    (he : ∀ᶠ z in 𝓝 p, π (tuple (unitChart E G) h (w z)) = m)
    (ha : conjBy (w p) k * a⁻¹ ∈ (unitChart E G).source) :
    let F := fun x => unitChart E G (conjBy (w x) k * a⁻¹)
    DifferentiableAt ℝ F p ∧ ∀ v, fderiv ℝ F p v = 0 := by
  let c := unitChart E G
  let u := c (1 : G)
  let b := w p
  let d (x : E) := c (b⁻¹ * w x)
  let Y (x : E) := tuple c h (b * c.symm x)
  have hc : (1 : G) ∈ c.source := mem_chart_source E _
  have h₀ : b⁻¹ * w p = 1 := inv_mul_cancel b
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x => b⁻¹ * w x) p :=
    contMDiffAt_const.mul hw
  have hd : DifferentiableAt ℝ d p := (chartAtOne hs h₀).differentiableAt (by simp)
  have hd₀ : d p = u := congrArg c h₀
  have hm : b⁻¹ * w p ∈ c.source := by rw [h₀]; exact hc
  have hn : ∀ᶠ x in 𝓝 p, b * c.symm (d x) = w x := by
    filter_upwards [hs.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hm)] with x hx
    change b * c.symm (c (b⁻¹ * w x)) = w x
    rw [c.left_inv hx]
    group
  obtain ⟨hY,hK⟩ := projectedKernel h b π hb hr
  have hY' : HasFDerivAt Y (fderiv ℝ Y u) (d p) := by rw [hd₀]; exact hY.hasFDerivAt
  have hz : HasFDerivAt (fun _ : E => m)
      (π.comp ((fderiv ℝ Y u).comp (fderiv ℝ d p))) p := by
    apply (π.hasFDerivAt.comp p (hY'.comp p hd.hasFDerivAt)).congr_of_eventuallyEq
    filter_upwards [hn,he] with x hx he'
    change m = π (tuple c h (b * c.symm (d x)))
    rw [hx]
    exact he'.symm
  have hcst : HasFDerivAt (fun _ : E => m) (0 : E →L[ℝ] (ι → E)) p :=
    hasFDerivAt_const _ _
  have hv (v : E) : baseD c h (fderiv ℝ d p v) = 0 := by
    apply hK
    exact congrArg (fun A : E →L[ℝ] (ι → E) => A v) (hz.unique hcst)
  let g (x : E) := c (conjBy (b * c.symm x) k * a⁻¹)
  have hge : (fun x => c (conjBy (w x) k * a⁻¹)) =ᶠ[𝓝 p] g ∘ d := by
    filter_upwards [hn] with x hx
    change c (conjBy (w x) k * a⁻¹) = c (conjBy (b * c.symm (d x)) k * a⁻¹)
    rw [hx]
  obtain ⟨hg,hdg⟩ := translatedEntry b k a ha
  obtain ⟨hf,hdf⟩ := chainAt hd hd₀ hg hge
  exact ⟨hf,fun v => (hdf v).trans (hdg _ (hk _ (hv v)))⟩

/-- A smooth curve or chart in the normalized slice is locally constant
on each orbit coordinate detected by the selected finite tuple. -/
theorem sliceConstant (h : ι → G) (k : G)
    (π : (ι → E) →L[ℝ] (ι → E)) (m : ι → E) (w : E → G)
    (hk : Detects (unitChart E G) h k)
    (hw : ∀ᶠ z in 𝓝 (unitChart E G 1),
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ w z ∧ InChart (unitChart E G) h (w z) ∧
      SpansAt (baseD (unitChart E G) h) π (fun x =>
        tupleAction (unitChart E G) h (x,tuple (unitChart E G) h (w z))) (unitChart E G 1) ∧
      π (tuple (unitChart E G) h (w z)) = m) :
    ∀ᶠ z in 𝓝 (unitChart E G 1), conjBy (w z) k = conjBy (w (unitChart E G 1)) k := by
  let c := unitChart E G
  let u := c (1 : G)
  let a := conjBy (w u) k
  have hk' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun _ : E => k) u := contMDiffAt_const
  have ht : ContinuousAt (fun z => conjBy (w z) k * a⁻¹) u :=
    (smoothConj hw.self_of_nhds.1 hk').continuousAt.mul continuousAt_const
  have ha : conjBy (w u) k * a⁻¹ ∈ c.source := by
    change a * a⁻¹ ∈ c.source
    rw [mul_inv_cancel]
    exact mem_chart_source E _
  have hm : ∀ᶠ z in 𝓝 u, conjBy (w z) k * a⁻¹ ∈ c.source :=
    ht.preimage_mem_nhds (c.open_source.mem_nhds ha)
  let F (z : E) := c (conjBy (w z) k * a⁻¹)
  have hd : ∀ᶠ z in 𝓝 u, DifferentiableAt ℝ F z ∧ ∀ v, fderiv ℝ F z v = 0 := by
    filter_upwards [hw,eventually_eventually_nhds.mpr hw,hm] with z hz hn hzm
    exact sliceDerivative h k a π m w z hk hz.1 hz.2.1 hz.2.2.1
      (hn.mono fun _ h' => h'.2.2.2) hzm
  filter_upwards [constantNear hd,hm] with z hz hzm
  have he := congrArg (fun x : E => c.symm x) hz
  change c.symm (c (conjBy (w z) k * a⁻¹)) = c.symm (c (conjBy (w u) k * a⁻¹)) at he
  rw [c.left_inv hzm,c.left_inv ha] at he
  exact mul_right_cancel he

end ComplexFiberBundle.Geometry.Energy.GaugeVariation
end
