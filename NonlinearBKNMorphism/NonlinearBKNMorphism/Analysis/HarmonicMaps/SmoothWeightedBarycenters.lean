import NonlinearBKNMorphism.Analysis.HarmonicMaps.HadamardSquaredDistanceHessian
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard.GeodesicallyComplete

set_option maxHeartbeats 2400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SimplyConnectedSpace M]
    {g : M → E →L[ℝ] E →L[ℝ] ℝ}

variable {ι : Type*} [Fintype ι]

/-- Finite weighted energy on a parameter neighborhood. -/
def baryEnergy (g : M → E →L[ℝ] E →L[ℝ] ℝ) (p : ι → M) (a : ι → ℝ) (q : M) : ℝ :=
  ∑ i, a i * D g (q,p i)

variable (C : GeodesicallyComplete g) (h : NPC g) (p : ι → M) (a : ι → ℝ)
include C h

lemma baryEnergy_smooth :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (baryEnergy g p a) := by
  unfold baryEnergy
  apply ContMDiff.sum
  intro i _
  exact contMDiff_const.mul ((C.D_smooth h).comp (contMDiff_id.prodMk contMDiff_const))

/-- A single positive weight bounds the sublevel through its center by
the exponential image of a compact ball. -/
lemma exists_baryMin (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) :
    ∃ q, ∀ y, baryEnergy g p a q ≤ baryEnergy g p a y := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < a j := by
    by_contra! hn
    have he : ∑ i, a i ≤ 0 := Finset.sum_nonpos fun i _ => hn i
    linarith
  let F := baryEnergy g p a
  let b := p j
  let A := 2 * F b / a j
  obtain ⟨r,hr,hb⟩ := quadratic_uniform_bound (h.pos b)
    (A := fun _ => A) continuous_const
  let S := C.exp b '' Metric.closedBall (0:E) r
  have hmem (q : M) (hq : F q ≤ F b) : q ∈ S := by
    have hle : a j * D g (q,b) ≤ F q := by
      apply Finset.single_le_sum (f := fun i => a i * D g (q,p i)) _ (Finset.mem_univ j)
      intro i _
      exact mul_nonneg (ha i) (div_nonneg (sq_nonneg _) (by norm_num))
    rw [C.D_eq_log h b q] at hle
    refine ⟨C.log h b q,?_,C.exp_log h b q⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply hb 0
    exact (le_div_iff₀ hj).mpr (by nlinarith)
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hS : IsCompact S :=
    (isCompact_closedBall (0:E) r).image (C.smooth_exp h b).continuous
  obtain ⟨q,_,hm⟩ := hS.exists_isMinOn ⟨b,hmem b le_rfl⟩
    (C.baryEnergy_smooth h p a).continuous.continuousOn
  refine ⟨q,fun y => ?_⟩
  rcases le_total (F y) (F b) with hy | hy
  · exact hm (hmem y hy)
  · exact (hm (hmem b le_rfl)).trans hy

lemma baryEnergy_hess (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) (q : M) (v : E) :
    g q v v ≤ hessian g (baryEnergy g p a) q v v := by
  let c := C.ray (init q v)
  let G : ι → M → ℝ := fun i y => D g (y,p i)
  have hG (i : ι) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (G i) :=
    (C.D_smooth h).comp (contMDiff_id.prodMk contMDiff_const)
  have hder (i : ι) (s : ℝ) : HasDerivAt (G i ∘ c) (deriv (G i ∘ c) s) s :=
    ((contMDiff_iff_contDiff.mp ((hG i).comp (C.ray_smooth h _))).differentiable
      (by simp) s).hasDerivAt
  have hsum : deriv (baryEnergy g p a ∘ c) =
      fun s => ∑ i, a i * deriv (G i ∘ c) s := by
    funext s
    exact (HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i y => a i * (G i ∘ c) y)
      (A' := fun i => a i * deriv (G i ∘ c) s)
      (fun i _ => (hder i s).const_mul (a i))).deriv
  have hsecond : HasDerivAt (deriv (baryEnergy g p a ∘ c))
      (∑ i, a i * hessian g (G i) q v v) 0 := by
    rw [hsum]
    exact HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i s => a i * deriv (G i ∘ c) s)
      (A' := fun i => a i * hessian g (G i) q v v)
      (fun i _ => (C.ray_hessian h q v (hG i)).const_mul (a i))
  rw [← hsecond.unique (C.ray_hessian h q v (C.baryEnergy_smooth h p a))]
  calc
    g q v v = ∑ i, a i * g q v v := by rw [← Finset.sum_mul,hs,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (C.radial_hessian_bound h (p i) q v) (ha i)

omit [SimplyConnectedSpace M] in
/-- Time translation identifies the first and second derivatives in
arbitrary ray coordinates with the corresponding ones at the origin. -/
lemma ray_second_lower {F : M → ℝ}
    (hF : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ F)
    (hH : ∀ q v, g q v v ≤ hessian g F q v v) (q : M) (v : E) (t : ℝ) :
    g q v v ≤ deriv (deriv (F ∘ C.ray (init q v))) t := by
  let z := init q v
  let u := C.flow t z
  let w : E := u.2
  let f := F ∘ C.ray z
  have he : F ∘ C.ray (init u.1 w) = fun r => f (r+t) := by
    funext r
    change F (C.flow r (C.flow t z)).1 = F (C.flow (r+t) z).1
    rw [C.add h]
  have hd := (C.ray_hessian h u.1 w hF).deriv
  rw [he,show deriv (fun r => f (r+t)) = (fun r => deriv f (r+t)) from
    funext (deriv_comp_add_const f t),deriv_comp_add_const,zero_add] at hd
  have hv : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (C.ray z) t 1 : E) = w := by
    rw [show mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (C.ray z) t =
      ((1 : ℝ →L[ℝ] ℝ).smulRight (C.flow t z).2) from
      ((C.velocity h z).1 t (mem_univ t)).mfderiv]
    change (1 : ℝ) • w = w
    exact one_smul ℝ w
  have hh : g u.1 w w = g q v v := by
    rw [← hv]
    exact C.ray_speed h q v t
  exact hh.ge.trans ((hH u.1 w).trans_eq hd.symm)

/-- It suffices that the given point be critical in *any* target chart.
The stronger strict inequality away from it makes the minimizer unique. -/
lemma strict_minimum_of_chart {F : M → ℝ}
    (hF : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ F)
    (hH : ∀ q v, g q v v ≤ hessian g F q v v)
    {b : M} {x : E} (hx : x ∈ (chartAt E b).target)
    (hz : fderiv ℝ (F ∘ (chartAt E b).symm) x = 0)
    (y : M) (hy : y ≠ (chartAt E b).symm x) :
    F ((chartAt E b).symm x) < F y := by
  let i := chartAt E b
  let q := i.symm x
  let v := C.log h q y
  let c := C.ray (init q v)
  have hq : c 0 = q := by
    change (C.flow 0 (init q v)).1 = q
    rw [C.start]
    rfl
  have h₁ : c 1 = y := C.exp_log h q y
  have hv : v ≠ 0 := by
    intro he
    apply hy
    change y = q
    rw [← h₁]
    change C.exp q v = q
    rw [he,C.exp_zero h]
  have hi : c 0 ∈ i.source := by rw [hq]; exact i.map_target hx
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ i.symm x := by
    have ht : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ i.symm (i (i.symm x)) :=
      (contMDiffOn_extChartAt_symm b).contMDiffAt
        ((isOpen_extChartAt_target b).mem_nhds ((extChartAt 𝓘(ℝ,E) b).map_source
          (by rw [extChartAt_source]; exact i.map_target hx)))
    rwa [i.right_inv hx] at ht
  have hd : HasFDerivAt (F ∘ i.symm) (0 : E →L[ℝ] ℝ) x := by
    rw [← hz]
    exact ((contMDiffAt_iff_contDiffAt.mp ((hF _).comp _ hs)).differentiableAt
      (by simp)).hasFDerivAt
  have hic : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (i ∘ c) 0 :=
    (contMDiffAt_extChartAt' (I := 𝓘(ℝ,E)) hi).comp _ (C.ray_smooth h _ _)
  have hbase : (i ∘ c) 0 = x := by rw [Function.comp_apply,hq,i.right_inv hx]
  have hd' : HasFDerivAt (F ∘ i.symm) (0 : E →L[ℝ] ℝ) ((i ∘ c) 0) :=
    hbase.symm ▸ hd
  have hd₀ : deriv (F ∘ c) 0 = 0 := by
    have ht := hd'.comp_hasDerivAt 0
      ((contMDiffAt_iff_contDiffAt.mp hic).differentiableAt (by simp)).hasDerivAt
    have he : F ∘ c =ᶠ[𝓝 0] F ∘ i.symm ∘ i ∘ c := by
      filter_upwards [(C.ray_smooth h (init q v) 0).continuousAt.eventually
        (i.open_source.eventually_mem hi)] with s hs'
      change F (c s) = F (i.symm (i (c s)))
      rw [i.left_inv hs']
    exact (ht.congr_of_eventuallyEq he).deriv
  have hmono : StrictMono (deriv (F ∘ c)) :=
    strictMono_of_deriv_pos fun t => (h.pos _ _ hv).trans_le (C.ray_second_lower h hF hH q v t)
  have hf : ContDiff ℝ ∞ (F ∘ c) :=
    contMDiff_iff_contDiff.mp (hF.comp (C.ray_smooth h _))
  obtain ⟨s,hs',he⟩ := exists_deriv_eq_slope (F ∘ c) zero_lt_one
    hf.continuous.continuousOn (hf.differentiable (by simp)).differentiableOn
  have hlt := hmono hs'.1
  rw [hd₀,he,sub_zero,div_one,Function.comp_apply,Function.comp_apply,hq,h₁] at hlt
  exact sub_pos.mp hlt

omit C h [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SimplyConnectedSpace M] in
lemma chart_stationary {F : M → ℝ} {q : M} (hm : ∀ y, F q ≤ F y) :
    fderiv ℝ (F ∘ (chartAt E q).symm) ((chartAt E q) q) = 0 := by
  apply IsLocalMin.fderiv_eq_zero
  apply Eventually.of_forall
  intro y
  change F ((chartAt E q).symm (chartAt E q q)) ≤ F _
  rw [(chartAt E q).left_inv (mem_chart_source E q)]
  exact hm _

lemma baryMin_unique (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    {q y : M} (hq : ∀ w, baryEnergy g p a q ≤ baryEnergy g p a w)
    (hy : ∀ w, baryEnergy g p a y ≤ baryEnergy g p a w) : y = q := by
  have hstat := chart_stationary (E := E) hq
  by_contra hn
  have hi := mem_chart_source E q
  have hneq : y ≠ (chartAt E q).symm (chartAt E q q) := by
    rwa [(chartAt E q).left_inv hi]
  have hh := C.strict_minimum_of_chart h (C.baryEnergy_smooth h p a)
    (C.baryEnergy_hess h p a ha hs) ((chartAt E q).map_source hi) hstat y hneq
  exact hh.not_ge (hy _)

omit C h

/-- Solve a nondegenerate critical-point equation while keeping the parameter.
Only the *finite active vector of weights* will be used as the parameter. -/
lemma local_critical {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] {a₀ : A} {x₀ : E} {f : A → E → ℝ}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (a₀,x₀))
    (hz : fderiv ℝ (f a₀) x₀ = 0)
    (hn : ∀ v, fderiv ℝ (fderiv ℝ (f a₀)) x₀ v = 0 → v = 0) :
    ∃ r : A → E, r a₀ = x₀ ∧ ContDiffAt ℝ ∞ r a₀ ∧
      ∀ᶠ a in 𝓝 a₀, fderiv ℝ (f a) (r a) = 0 := by
  let J : (E →L[ℝ] ℝ) ≃L[ℝ] E :=
    ((Module.finBasis ℝ E).toDualEquiv.trans LinearMap.toContinuousLinearMap).symm.toContinuousLinearEquiv
  let G := fun z : A × E => fderiv ℝ (f z.1) z.2
  let B := fun z : A × E => (z.1,J (G z))
  have hG : ContDiffAt ℝ ∞ G (a₀,x₀) := by
    have ht : ContDiffAt ℝ ∞ (Function.uncurry (fun z : A × E => f z.1))
        ((a₀,x₀),x₀) :=
      hf.comp (f := fun u : (A × E) × E => (u.1.1,u.2)) ((a₀,x₀),x₀)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact ht.fderiv contDiffAt_snd (by simp)
  have hB : ContDiffAt ℝ ∞ B (a₀,x₀) :=
    contDiffAt_fst.prodMk (J.contDiff.contDiffAt.comp _ hG)
  have hD := (hG.differentiableAt (by simp)).hasFDerivAt
  have hB' := hasFDerivAt_fst.prodMk (J.hasFDerivAt.comp _ hD)
  have hk : ∀ u, fderiv ℝ B (a₀,x₀) u = 0 → u = 0 := by
    rintro ⟨w,v⟩ hu
    rw [show fderiv ℝ B (a₀,x₀) = _ from hB'.fderiv] at hu
    change (w,J (fderiv ℝ G (a₀,x₀) (w,v))) = (0,0) at hu
    obtain ⟨rfl,hv⟩ := Prod.mk.inj hu
    have h₃ := hD.comp x₀ (hasFDerivAt_prodMk_right a₀ x₀)
    have hzero : v = 0 := by
      apply hn
      change fderiv ℝ (G ∘ (fun y => (a₀,y))) x₀ v = 0
      rw [h₃.fderiv]
      exact J.injective (hv.trans J.map_zero.symm)
    rw [hzero]
    rfl
  obtain ⟨e,he,hm,hi⟩ := local_inverse hB hk
  let j := fun a : A => (a,(0:E))
  have hb : B (a₀,x₀) = j a₀ := by simp [B,j,G,hz]
  have hj : ContDiffAt ℝ ∞ j a₀ := contDiffAt_id.prodMk contDiffAt_const
  have hj₀ : e (a₀,x₀) = j a₀ := he ▸ hb
  rw [hb] at hi
  refine ⟨fun a => (e.symm (j a)).2,?_,(hi.comp _ hj).snd,?_⟩
  · change (e.symm (j a₀)).2 = x₀
    rw [← hj₀,e.left_inv hm]
  have hmem : j a₀ ∈ e.target := by rw [← hj₀]; exact e.map_source hm
  filter_upwards [hj.continuousAt.eventually (e.open_target.eventually_mem hmem)] with a ha
  have hq := e.right_inv ha
  rw [he] at hq
  change ((e.symm (j a)).1,J (G (e.symm (j a)))) = (a,0) at hq
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hq
  have h₃ : fderiv ℝ (f (e.symm (j a)).1) (e.symm (j a)).2 = 0 :=
    J.injective (h₂.trans J.map_zero.symm)
  rwa [h₁] at h₃

include C h

/-- In a chart about the minimizer the Christoffel term vanishes.
The inverse theorem on all real weights gives a smooth branch, which
is a minimizer whenever the weights belong to the probability simplex. -/
lemma baryMin_branch (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    {q : M} (hm : ∀ y, baryEnergy g p a q ≤ baryEnergy g p a y) :
    ∃ b : (ι → ℝ) → M, ContMDiffAt 𝓘(ℝ,ι → ℝ) 𝓘(ℝ,E) ∞ b a ∧
      ∀ᶠ w in 𝓝 a, (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
        ∀ y, baryEnergy g p w (b w) ≤ baryEnergy g p w y := by
  let i := chartAt E q
  let x := i q
  let F := fun w : ι → ℝ => baryEnergy g p w ∘ i.symm
  have hs₀ : q ∈ i.source := mem_chart_source E q
  have hx : x ∈ i.target := i.map_source hs₀
  have hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ i.symm x :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds ((extChartAt 𝓘(ℝ,E) q).map_source
        (by rw [extChartAt_source]; exact hs₀)))
  have hF : ContDiffAt ℝ ∞ (Function.uncurry F) (a,x) := by
    change ContDiffAt ℝ ∞ (fun z : (ι → ℝ) × E => ∑ k, z.1 k * D g (i.symm z.2,p k)) (a,x)
    apply ContDiffAt.sum
    intro k _
    have hk : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun y => D g (i.symm y,p k)) x :=
      (C.D_smooth h _).comp x (hi.prodMk contMDiffAt_const)
    have hp : ContDiffAt ℝ ∞ (fun z : (ι → ℝ) × E => z.1 k) (a,x) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k).contDiff.contDiffAt.comp
        (a,x) contDiffAt_fst
    exact hp.mul ((contMDiffAt_iff_contDiffAt.mp hk).comp (f := Prod.snd) (a,x) contDiffAt_snd)
  have hz : fderiv ℝ (F a) x = 0 := chart_stationary (E := E) hm
  have hn (v : E) (hv : fderiv ℝ (fderiv ℝ (F a)) x v = 0) : v = 0 := by
    by_contra hne
    have h₀ := (h.pos q v hne).trans_le (C.baryEnergy_hess h p a ha hs q v)
    change 0 < fderiv ℝ (fderiv ℝ (F a)) x v v -
      fderiv ℝ (F a) x (symbols g q x v v) at h₀
    simp [hz,hv] at h₀
  obtain ⟨r,hr,hr',hr''⟩ := local_critical hF hz hn
  refine ⟨i.symm ∘ r,hi.comp_of_eq hr'.contMDiffAt hr,?_⟩
  have hmem : r a ∈ i.target := hr.symm ▸ hx
  filter_upwards [hr'',hr'.continuousAt.eventually (i.open_target.eventually_mem hmem)]
    with w hw hw'
  intro ha' hs' y
  by_cases hy : y = i.symm (r w)
  · exact le_of_eq (congrArg _ hy.symm)
  · exact (C.strict_minimum_of_chart h (C.baryEnergy_smooth h p w)
      (C.baryEnergy_hess h p w ha' hs') hw' hw y hy).le

omit C h

variable {κ T : Type*} [TopologicalSpace T]

/-- Half the sum of the weighted squared Riemannian distances. -/
def weightedEnergy (g : M → E →L[ℝ] E →L[ℝ] ℝ) (p : κ → M)
    (w : κ → T → ℝ) (t : T) (q : M) :=
  ∑' i, w i t * D g (q,p i)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SimplyConnectedSpace M] in
/-- The same finite index set works on a neighborhood, including at
points where some active weights vanish. -/
lemma active_weights (g : M → E →L[ℝ] E →L[ℝ] ℝ) (p : κ → M) (w : κ → T → ℝ)
    (hf : LocallyFinite (fun i => Function.support (w i)))
    (hs : ∀ t, HasSum (fun i => w i t) 1) (t : T) :
    ∃ K : Finset κ, ∀ᶠ s in 𝓝 t, (∑ i : K, w i s = 1) ∧
      weightedEnergy g p w s =
        baryEnergy g (fun i : K => p i) (fun i => w i s) := by
  classical
  obtain ⟨U,hU,hK⟩ := hf t
  let K := hK.toFinset
  refine ⟨K,?_⟩
  filter_upwards [hU] with s hsu
  have hz (i : κ) (hi : i ∉ K) : w i s = 0 := by
    by_contra hn
    exact hi (hK.mem_toFinset.mpr ⟨s,hn,hsu⟩)
  constructor
  · rw [Finset.univ_eq_attach,Finset.sum_attach K (fun i => w i s)]
    exact (tsum_eq_sum (f := fun i => w i s) hz).symm.trans (hs s).tsum_eq
  · funext q
    unfold weightedEnergy baryEnergy
    rw [Finset.univ_eq_attach,Finset.sum_attach K (fun i => w i s * D g (q,p i))]
    exact tsum_eq_sum fun i hi => by rw [hz i hi,zero_mul]

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
    {I : ModelWithCorners ℝ V H} [ChartedSpace H T]

include C h

/-- Every locally finite smooth probability vector on a parameter
manifold has a smooth, uniquely minimizing Hadamard barycenter. The
covariance assertion is pointwise and requires no action on the parameter
manifold and no regularity assumptions on the distance-preserving bijection. -/
theorem smoothWeightedBarycenters (p : κ → M) (w : κ → T → ℝ)
    (hw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (w i))
    (hf : LocallyFinite (fun i => Function.support (w i)))
    (ha : ∀ i t, 0 ≤ w i t) (hs : ∀ t, HasSum (fun i => w i t) 1) :
    ∃ b : T → M, ContMDiff I 𝓘(ℝ,E) ∞ b ∧
      (∀ t y, weightedEnergy g p w t (b t) ≤ weightedEnergy g p w t y) ∧
      (∀ t q, (∀ y, weightedEnergy g p w t q ≤ weightedEnergy g p w t y) → q = b t) ∧
      ∀ s t (τ : κ ≃ κ) (A : M ≃ M),
        (∀ x y, distance g (A x) (A y) = distance g x y) →
        (∀ i, w (τ i) s = w i t) → (∀ i, p (τ i) = A (p i)) → b s = A (b t) := by
  have hex (t : T) : ∃ q, ∀ y, weightedEnergy g p w t q ≤ weightedEnergy g p w t y := by
    obtain ⟨K,hK⟩ := active_weights g p w hf hs t
    obtain ⟨h₁,h₂⟩ := hK.self_of_nhds
    rw [h₂]
    exact C.exists_baryMin h _ _ (fun i => ha i t) h₁
  choose b hb using hex
  have hu (t : T) (q : M)
      (hq : ∀ y, weightedEnergy g p w t q ≤ weightedEnergy g p w t y) : q = b t := by
    obtain ⟨K,hK⟩ := active_weights g p w hf hs t
    obtain ⟨h₁,h₂⟩ := hK.self_of_nhds
    have hm := hb t
    rw [h₂] at hm hq
    exact C.baryMin_unique h (fun i : K => p i) (fun i => w i t) (fun i => ha i t) h₁ hm hq
  refine ⟨b,?_,hb,hu,?_⟩
  · intro t
    obtain ⟨K,hK⟩ := active_weights g p w hf hs t
    let W : T → K → ℝ := fun s i => w i s
    have hW : ContMDiffAt I 𝓘(ℝ,K → ℝ) ∞ W t :=
      contMDiffAt_pi_module_iff.mpr (fun i => hw i t)
    obtain ⟨h₁,h₂⟩ := hK.self_of_nhds
    have hm := hb t
    rw [h₂] at hm
    obtain ⟨r,hr,hr'⟩ := C.baryMin_branch h (fun i : K => p i) (W t)
      (fun i => ha i t) h₁ hm
    apply (hr.comp t hW).congr_of_eventuallyEq
    filter_upwards [hK,hW.continuousAt.eventually hr'] with s hK' hs'
    apply Eq.symm
    apply hu
    rw [hK'.2]
    exact hs' (fun i => ha i s) hK'.1
  · intro s t τ A hA hτ hp
    have hind (q : M) : weightedEnergy g p w s (A q) = weightedEnergy g p w t q := by
      unfold weightedEnergy
      rw [← τ.tsum_eq (fun i => w i s * D g (A q,p i))]
      apply tsum_congr
      intro i
      rw [hτ,hp]
      simp only [D,hA]
    apply Eq.symm
    apply hu
    intro y
    obtain ⟨q,rfl⟩ := A.surjective y
    rw [hind,hind]
    exact hb t q

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard.GeodesicallyComplete
end
