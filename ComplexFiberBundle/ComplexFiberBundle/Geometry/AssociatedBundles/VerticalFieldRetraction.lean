import ComplexFiberBundle.Geometry.AssociatedBundles.EffectiveRepresentationDescent

noncomputable section
open Filter Set
open NonlinearHodge.PaperGeometry (ComplexManifold)
open NzLean.Arithmetic.AssociatedTau
open NzLean.ComplexGeometry.HolomorphicTau
open scoped Manifold ContDiff Topology Classical
namespace NzLean.HolomorphicConnections.RetractEffectiveDolbeaultPrimitives
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
universe u v w

/- Integrate the left-invariant vector field with initial velocity v.
If every orbit differential annihilates v, each orbit of the curve
is locally stationary. Effectivity then forces the curve to equal 1. -/

private def PairAt {X Y Z E F L : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup L] [NormedSpace ℂ L]
    (e : OpenPartialHomeomorph X E) (d : OpenPartialHomeomorph Y F)
    (c : OpenPartialHomeomorph Z L) (x : X) (y : Y) (f : X → Y → Z) : Prop :=
  (∀ᶠ p in 𝓝 (e x,d y), f (e.symm p.1) (d.symm p.2) ∈ c.source) ∧
    ContDiffAt ℂ ∞ (fun p : E × F => c (f (e.symm p.1) (d.symm p.2))) (e x,d y)

private theorem pairAt_of_hol {A B C : ComplexManifold.{u}}
    {f : A.carrier → B.carrier → C.carrier} (h : HolTwo A B C f)
    (x : A.carrier) (y : B.carrier) (z : C.carrier)
    (hz : f x y ∈ (chartAt C.model z).source) :
    PairAt (chartAt A.model x) (chartAt B.model y) (chartAt C.model z) x y f := by
  exact h x y z hz

private theorem inverse_at_one {K : ComplexManifold.{u}} [Group K.carrier]
    (hg : ComplexGroup K) : ContinuousAt (fun k : K.carrier => k⁻¹) 1 := by
  let e := chartAt K.model (1 : K.carrier)
  have he : (1 : K.carrier) ∈ e.source := mem_chart_source _ _
  have hi : Regular K K 1 1 (fun k => k⁻¹) :=
    hg.2 1 1 (by rw [inv_one]; exact he)
  have core (hs : ∀ᶠ z in 𝓝 (e 1), (e.symm z)⁻¹ ∈ e.source)
      (hd : ContDiffAt ℂ ∞ (fun z => e ((e.symm z)⁻¹)) (e 1)) :
      ContinuousAt (fun k : K.carrier => k⁻¹) 1 := by
    have t : Tendsto (fun z => e ((e.symm z)⁻¹)) (𝓝 (e 1)) (𝓝 (e 1)) := by
      simpa only [e.left_inv he,inv_one] using hd.continuousAt.tendsto
    have b : Tendsto e.symm (𝓝 (e 1)) (𝓝 (1 : K.carrier)) := by
      simpa only [e.left_inv he] using (e.symm.continuousAt (e.map_source he)).tendsto
    have tc := (e.continuousAt he).tendsto
    change Tendsto (fun k : K.carrier => k⁻¹) (𝓝 (1 : K.carrier))
      (𝓝 ((1 : K.carrier)⁻¹))
    rw [inv_one]
    refine (b.comp (t.comp tc)).congr' ?_
    filter_upwards [e.open_source.mem_nhds he,tc.eventually hs] with k hk hks
    change e.symm (e ((e.symm (e k))⁻¹)) = k⁻¹
    rw [e.left_inv hks,e.left_inv hk]
  first
  | exact hi.1
  | exact hi.2
  | exact core hi.2 hi.1
  | exact core hi.1 hi.2

private theorem complex_comp_at {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    {n : WithTop ENat} {x : A} {f : A → B} {g : B → C}
    (hf : ContDiffAt ℂ n f x) (hg : ContDiffAt ℂ n g (f x)) :
    ContDiffAt ℂ n (fun z => g (f z)) x := by
  exact hg.comp x hf

section Curves

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

private theorem diff_near {f : E → F} {x : E} (h : ContDiffAt ℂ ∞ f x) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z := by
  have h1 : ContDiffAt ℂ 1 f x := h.of_le (by simp)
  filter_upwards [h1.eventually (by simp)] with z hz
  exact hz.differentiableAt (by simp)

private theorem on_path {a : ℝ → E} {t : ℝ} {v : E} {f : E → F}
    (ha : HasDerivAt a v t) (hf : DifferentiableAt ℂ f (a t)) :
    HasDerivAt (fun s => f (a s)) (fderiv ℂ f (a t) v) t := by
  exact (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t ha

private theorem on_second {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
    (x : A) {a : ℝ → E} {t : ℝ} {v : E} {f : A × E → F}
    (ha : HasDerivAt a v t) (hf : DifferentiableAt ℂ f (x,a t)) :
    HasDerivAt (fun s => f (x,a s)) (fderiv ℂ f (x,a t) (0,v)) t := by
  have h : HasDerivAt (fun s => (x,a s)) ((0 : A),v) t :=
    (hasDerivAt_const t x).prodMk ha
  exact on_path (f := f) h hf

private theorem solve_velocity [CompleteSpace E] (m : E × E → E) (c v : E)
    (hm : ContDiffAt ℂ ∞ m (c,c)) :
    ∃ a : ℝ → E, a 0 = c ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt a (fderiv ℂ m (a t,c) (0,v)) t := by
  let V : E → E := fun z => fderiv ℂ m (z,c) (0,v)
  have hV : ContDiffAt ℂ 1 V c := by
    have hd : ContDiffAt ℂ 1 (fderiv ℂ m) (c,c) := hm.fderiv_right (by decide)
    have hp : ContDiffAt ℂ 1 (fun z : E => (z,c)) c :=
      contDiffAt_id.prodMk contDiffAt_const
    have hv : ContDiffAt ℂ 1 (fun _ : E => ((0 : E),v)) c := contDiffAt_const
    have hdc := complex_comp_at hp hd
    exact hdc.clm_apply hv
  have hr : ContDiffAt ℝ 1 V c := hV.restrict_scalars ℝ
  obtain ⟨ρ,hρ,δ,hδ,hsol⟩ :=
    hr.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt (0 : ℝ)
  obtain ⟨a,ha,hda⟩ := hsol c (Metric.mem_closedBall_self hρ.le)
  refine ⟨a,ha,?_⟩
  have hI : Ioo ((0 : ℝ) - δ) (0 + δ) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ)
  filter_upwards [hI] with t ht
  exact hda t ht

private theorem constant_germ {f : ℝ → F} {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, HasDerivAt f 0 s) : ∀ᶠ s in 𝓝 t, f s = f t := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  have hd : ∀ z ∈ Metric.ball t r, HasDerivAt f 0 z := fun _ hz => hb hz
  have bound : ∀ z ∈ Metric.ball t r, ‖deriv f z‖ ≤ (0 : ℝ) := by
    intro z hz
    rw [(hd z hz).deriv,norm_zero]
  filter_upwards [Metric.ball_mem_nhds t hr] with s hs
  have hle := (convex_ball t r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hd z hz).differentiableAt) bound (Metric.mem_ball_self hr) hs
  simpa [sub_eq_zero] using hle

private theorem propagate {Z : Type*} (D : Set ℝ) (ho : IsOpen D)
    (hc : IsPreconnected D) (f : ℝ → Z)
    (hl : ∀ t ∈ D, ∀ᶠ s in 𝓝 t, f s = f t)
    {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) : f y = f x := by
  by_contra hn
  let U := {t | t ∈ D ∧ f t = f x}
  let V := {t | t ∈ D ∧ f t ≠ f x}
  have hu : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    filter_upwards [ho.mem_nhds ht.1,hl t ht.1] with s hs he
    exact ⟨hs,he.trans ht.2⟩
  have hv : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    filter_upwards [ho.mem_nhds ht.1,hl t ht.1] with s hs he
    exact ⟨hs,fun e => ht.2 (he.symm.trans e)⟩
  have cover : D ⊆ U ∪ V := by
    intro t ht
    by_cases e : f t = f x
    · exact Or.inl ⟨ht,e⟩
    · exact Or.inr ⟨ht,e⟩
  obtain ⟨z,_,hzu,hzv⟩ := hc U V hu hv cover ⟨x,hx,hx,rfl⟩ ⟨y,hy,hy,hn⟩
  exact hzv.2 hzu.2

private theorem group_curve {T : Type*} [Group T] [TopologicalSpace T]
    [CompleteSpace E] (e : OpenPartialHomeomorph T E) (he : (1 : T) ∈ e.source)
    (hm : PairAt e e e 1 1 (fun x y => x * y))
    (hinv : ContinuousAt (fun x : T => x⁻¹) 1) (v : E) :
    ∃ g : ℝ → T, g 0 = 1 ∧ ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Metric.ball (0 : ℝ) r,
        (∀ᶠ s in 𝓝 t, (g t)⁻¹ * g s ∈ e.source) ∧
        HasDerivAt (fun s => e ((g t)⁻¹ * g s)) v t := by
  let c := e 1
  let m : E × E → E := fun p => e (e.symm p.1 * e.symm p.2)
  have hc : c ∈ e.target := e.map_source he
  have ec : e.symm c = (1 : T) := e.left_inv he
  have hmc : ContDiffAt ℂ ∞ m (c,c) := hm.2
  obtain ⟨a,a0,da⟩ := solve_velocity m c v hmc
  let g : ℝ → T := fun t => e.symm (a t)
  have ta : Tendsto a (𝓝 (0 : ℝ)) (𝓝 c) := by
    rw [← a0]
    exact da.self_of_nhds.continuousAt
  have tg : Tendsto g (𝓝 (0 : ℝ)) (𝓝 1) := by
    have h := (e.symm.continuousAt hc).tendsto.comp ta
    rw [ec] at h
    exact h
  have ti : Tendsto (fun t => (g t)⁻¹) (𝓝 (0 : ℝ)) (𝓝 1) := by
    simpa only [Function.comp_def,inv_one] using hinv.tendsto.comp tg
  have tw : Tendsto (fun t => e ((g t)⁻¹)) (𝓝 (0 : ℝ)) (𝓝 c) :=
    (e.continuousAt he).tendsto.comp ti
  have hu : {p : E × E | e.symm p.1 * e.symm p.2 ∈ e.source ∧
      DifferentiableAt ℂ m p} ∈ 𝓝 (c,c) := hm.1.and (diff_near hmc)
  obtain ⟨O,hsub,ho,hmem⟩ := mem_nhds_iff.mp hu
  have tl : Tendsto (fun t => (a t,c)) (𝓝 (0 : ℝ)) (𝓝 (c,c)) :=
    ta.prodMk_nhds tendsto_const_nhds
  have tr : Tendsto (fun t => (e ((g t)⁻¹),a t)) (𝓝 (0 : ℝ)) (𝓝 (c,c)) :=
    tw.prodMk_nhds ta
  have hl : ∀ᶠ t in 𝓝 (0 : ℝ), (a t,c) ∈ O := tl (ho.mem_nhds hmem)
  have hr : ∀ᶠ t in 𝓝 (0 : ℝ), (e ((g t)⁻¹),a t) ∈ O := tr (ho.mem_nhds hmem)
  have hat : ∀ᶠ t in 𝓝 (0 : ℝ), a t ∈ e.target := ta (e.open_target.mem_nhds hc)
  have hit : ∀ᶠ t in 𝓝 (0 : ℝ), (g t)⁻¹ ∈ e.source := ti (e.open_source.mem_nhds he)
  have hcurve : ∀ᶠ t in 𝓝 (0 : ℝ),
      (∀ᶠ s in 𝓝 t, (g t)⁻¹ * g s ∈ e.source) ∧
      HasDerivAt (fun s => e ((g t)⁻¹ * g s)) v t := by
    filter_upwards [da,hat,hit,hl,hr] with t dt ht hi hL hR
    let w := e ((g t)⁻¹)
    have hw : e.symm w = (g t)⁻¹ := e.left_inv hi
    have dL : DifferentiableAt ℂ m (a t,c) := (hsub hL).2
    have dR : DifferentiableAt ℂ m (w,a t) := (hsub hR).2
    have sourceL : ∀ᶠ z in 𝓝 c, g t * e.symm z ∈ e.source := by
      have tz : Tendsto (fun z : E => (a t,z)) (𝓝 c) (𝓝 (a t,c)) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      have hz : ∀ᶠ z in 𝓝 c, (a t,z) ∈ O := tz (ho.mem_nhds hL)
      exact hz.mono (fun _ h => (hsub h).1)
    have sourceR : ∀ᶠ s in 𝓝 t, (g t)⁻¹ * g s ∈ e.source := by
      have ts : Tendsto (fun s => (w,a s)) (𝓝 t) (𝓝 (w,a t)) :=
        tendsto_const_nhds.prodMk_nhds dt.continuousAt
      have hs : ∀ᶠ s in 𝓝 t, (w,a s) ∈ O := ts (ho.mem_nhds hR)
      filter_upwards [hs] with s h
      have h' : e.symm w * g s ∈ e.source := (hsub h).1
      rwa [hw] at h'
    refine ⟨sourceR,?_⟩
    let line : ℝ → E := fun r => c + r • v
    have l0 : line 0 = c := by simp [line]
    have dl : HasDerivAt line v 0 := by
      have hlin := (hasDerivAt_const (0 : ℝ) c).add
        ((hasDerivAt_id (0 : ℝ)).smul_const v)
      simp only [one_smul,zero_add] at hlin
      exact hlin
    let u : ℝ → E := fun r => m (a t,line r)
    have u0 : u 0 = a t := by
      change e (e.symm (a t) * e.symm (line 0)) = a t
      rw [l0,ec,mul_one,e.right_inv ht]
    have du : HasDerivAt u (fderiv ℂ m (a t,c) (0,v)) 0 := by
      have h := on_second (f := m) (a t) dl (by rw [l0]; exact dL)
      rw [l0] at h
      exact h
    have dk := on_second (f := m) w du (by rw [u0]; exact dR)
    rw [u0] at dk
    have eq : (fun r => m (w,u r)) =ᶠ[𝓝 (0 : ℝ)] line := by
      have tend : Tendsto line (𝓝 0) (𝓝 c) := by
        rw [← l0]
        exact dl.continuousAt
      have target : ∀ᶠ r in 𝓝 (0 : ℝ), line r ∈ e.target :=
        tend (e.open_target.mem_nhds hc)
      filter_upwards [tend.eventually sourceL,target] with r hsrc htar
      change e (e.symm w * e.symm (e (g t * e.symm (line r)))) = line r
      rw [hw,e.left_inv hsrc,inv_mul_cancel_left,e.right_inv htar]
    have val := dk.unique (dl.congr_of_eventuallyEq eq)
    have ds := on_second (f := m) w dt dR
    rw [val] at ds
    refine ds.congr_of_eventuallyEq (Eventually.of_forall ?_)
    intro s
    change e ((g t)⁻¹ * g s) = e (e.symm w * g s)
    rw [hw]
  obtain ⟨r,hr',hb⟩ := Metric.mem_nhds_iff.mp hcurve
  refine ⟨g,?_,r,hr',fun _ ht => hb ht⟩
  change e.symm (a 0) = 1
  rw [a0,ec]

private theorem orbit_constant {T Z : Type*} [Group T] [TopologicalSpace T]
    [TopologicalSpace Z] [MulAction T Z]
    (e : OpenPartialHomeomorph T E) (d : OpenPartialHomeomorph Z F)
    (y : Z) (hy : y ∈ d.source) (v : E)
    (ha : PairAt e d d 1 y (fun k z => k • z))
    (hv : fderiv ℂ (fun x => d (e.symm x • y)) (e 1) v = 0)
    (g : ℝ → T) (g0 : g 0 = 1) (r : ℝ) (hr : 0 < r)
    (path : ∀ t ∈ Metric.ball (0 : ℝ) r,
      (∀ᶠ s in 𝓝 t, (g t)⁻¹ * g s ∈ e.source) ∧
      HasDerivAt (fun s => e ((g t)⁻¹ * g s)) v t) :
    ∀ t ∈ Metric.ball (0 : ℝ) r, g t • y = y := by
  let D := Metric.ball (0 : ℝ) r
  let c := e 1
  let A : E × F → F := fun p => d (e.symm p.1 • d.symm p.2)
  let H : E → F := fun x => d (e.symm x • y)
  have hA : ContDiffAt ℂ ∞ A (c,d y) := ha.2
  have hp : DifferentiableAt ℂ (fun z : E => (z,d y)) c :=
    differentiableAt_id.prodMk (differentiableAt_const (d y))
  have hH : DifferentiableAt ℂ H c := by
    have eq : H = A ∘ (fun z => (z,d y)) := by
      funext z
      change d (e.symm z • y) = d (e.symm z • d.symm (d y))
      rw [d.left_inv hy]
    rw [eq]
    exact (hA.differentiableAt (by simp)).comp c hp
  have hsrc : ∀ᶠ z in 𝓝 c, e.symm z • y ∈ d.source := by
    have tp : Tendsto (fun z : E => (z,d y)) (𝓝 c) (𝓝 (c,d y)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [tp.eventually ha.1] with z hz
    change e.symm z • d.symm (d y) ∈ d.source at hz
    rwa [d.left_inv hy] at hz
  let k : ℝ → ℝ → T := fun t s => (g t)⁻¹ * g s
  let z : ℝ → ℝ → E := fun t s => e (k t s)
  let foot : ℝ → ℝ → F := fun t s => d (k t s • y)
  have z0 (t : ℝ) : z t t = c := by simp [z,k,c]
  have tz (t : ℝ) (ht : t ∈ D) : Tendsto (z t) (𝓝 t) (𝓝 c) := by
    rw [← z0 t]
    exact (path t ht).2.continuousAt
  have dh0 : fderiv ℂ H c v = 0 := hv
  have base (t : ℝ) (ht : t ∈ D) :
      HasDerivAt (foot t) 0 t ∧ ∀ᶠ s in 𝓝 t, k t s • y ∈ d.source := by
    have dz : HasDerivAt (z t) v t := (path t ht).2
    have hd := on_path (f := H) dz (by rw [z0 t]; exact hH)
    rw [z0 t,dh0] at hd
    constructor
    · refine hd.congr_of_eventuallyEq ?_
      filter_upwards [(path t ht).1] with s hs
      change d (k t s • y) = d (e.symm (e (k t s)) • y)
      rw [e.left_inv (show k t s ∈ e.source from hs)]
    · filter_upwards [(path t ht).1,(tz t ht).eventually hsrc] with s hs hu
      change e.symm (e (k t s)) • y ∈ d.source at hu
      rwa [e.left_inv (show k t s ∈ e.source from hs)] at hu
  have ho : IsOpen D := Metric.isOpen_ball
  have localOrbit : ∀ t ∈ D, ∀ᶠ s in 𝓝 t, g s • y = g t • y := by
    intro t ht
    have df : ∀ᶠ s in 𝓝 t, HasDerivAt (foot t) 0 s := by
      have tp : Tendsto (fun s => (z t s,d y)) (𝓝 t) (𝓝 (c,d y)) :=
        (tz t ht).prodMk_nhds tendsto_const_nhds
      filter_upwards [ho.mem_nhds ht,(path t ht).1,tp.eventually (diff_near hA)]
        with s hs hu hd
      have fs : foot s s = d y := by simp [foot,k]
      have dc := on_second (f := A) (z t s) (base s hs).1 (by rw [fs]; exact hd)
      rw [show ((0 : E),(0 : F)) = (0 : E × F) from rfl,map_zero] at dc
      refine dc.congr_of_eventuallyEq ?_
      filter_upwards [(base s hs).2] with u hsu
      change d (k t u • y) = d (e.symm (e (k t s)) • d.symm (d (k s u • y)))
      rw [e.left_inv (show k t s ∈ e.source from hu),d.left_inv hsu]
      simp only [k,mul_smul,smul_inv_smul]
    filter_upwards [constant_germ df,(base t ht).2] with s he hs
    have eq : d (k t s • y) = d y := by simpa [foot,k] using he
    have eq' := congrArg (fun a => d.symm a) eq
    rw [d.left_inv hs,d.left_inv hy] at eq'
    simpa only [k,mul_smul,smul_inv_smul] using congrArg (fun a => g t • a) eq'
  intro t ht
  have eq := propagate D ho (convex_ball (0 : ℝ) r).isPreconnected
    (fun s => g s • y) localOrbit (Metric.mem_ball_self hr) ht
  simpa only [g0,one_smul] using eq

end Curves

section LieCoordinates

variable {G K Y : ComplexManifold.{u}} [Group G.carrier] [Group K.carrier]
  [MulAction G.carrier Y.carrier] [MulAction K.carrier Y.carrier]

private theorem zero_orbit_velocity (D : EffectivePresentation G K Y) (v : K.model)
    (hv : ∀ y : Y.carrier,
      fderiv ℂ (fun z => (chartAt Y.model y)
        ((chartAt K.model (1 : K.carrier)).symm z • y))
        ((chartAt K.model (1 : K.carrier)) 1) v = 0) : v = 0 := by
  letI : NormedSpace ℝ K.model := NormedSpace.restrictScalars ℝ ℂ K.model
  letI : IsScalarTower ℝ ℂ K.model := by
    constructor
    intro r z a
    change (r • z) • a = (algebraMap ℝ ℂ r) • (z • a)
    rw [Algebra.smul_def r z,mul_smul]
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  letI : IsScalarTower ℝ ℂ Y.model := by
    constructor
    intro r z a
    change (r • z) • a = (algebraMap ℝ ℂ r) • (z • a)
    rw [Algebra.smul_def r z,mul_smul]
  letI : CompleteSpace K.model := FiniteDimensional.completeSpace ℂ K.model
  let e := chartAt K.model (1 : K.carrier)
  have he : (1 : K.carrier) ∈ e.source := mem_chart_source _ _
  have hm : PairAt e e e 1 1 (fun a b => a * b) :=
    pairAt_of_hol (A := K) (B := K) (C := K) D.groupHol.1 1 1 1
      (by rw [one_mul]; exact he)
  obtain ⟨g,g0,r,hr,path⟩ := group_curve e he hm (inverse_at_one D.groupHol) v
  have fixed (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) r) : g t = 1 := by
    apply quotient_faithful D
    intro y
    let d := chartAt Y.model y
    have hy : y ∈ d.source := mem_chart_source _ _
    have ha : PairAt e d d 1 y (fun k a => k • a) :=
      pairAt_of_hol (A := K) (B := Y) (C := Y) D.actionHol 1 y y
        (by rw [one_smul]; exact hy)
    exact orbit_constant e d y hy v ha (hv y) g g0 r hr path t ht
  have hd := (path 0 (Metric.mem_ball_self hr)).2
  have hz : HasDerivAt (fun t => e ((g 0)⁻¹ * g t)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (e 1)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
    rw [g0,fixed t ht,inv_one,one_mul]
  exact hd.unique hz

def lieQuotient (D : EffectivePresentation G K Y) :
    K.model →ₗ[ℂ] Effective D.actionHol :=
  (LinearMap.ker (tau0 D.actionHol)).mkQ

def signedAction (D : EffectivePresentation G K Y) : K.model →ₗ[ℂ] H0 Y :=
  (tauHat0 D.actionHol).comp (lieQuotient D)

/-- Equation eq:tau0 uses the initial velocity of exp(-tv).
This is the negative differential of the orbit map. -/
theorem signedAction_apply (D : EffectivePresentation G K Y) (v : K.model)
    (y : Y.carrier) :
    (signedAction D v).val y =
      -(fderiv ℂ (fun z => (chartAt Y.model y)
        ((chartAt K.model (1 : K.carrier)).symm z • y))
        ((chartAt K.model (1 : K.carrier)) 1) v) :=
  quotientOrbitFormula D.actionHol v y

/-- Effectivity identifies the quotient Lie algebra of Lemma 2.35
with the whole Lie algebra of the effective group. -/
def lieCoordinates (D : EffectivePresentation G K Y) :
    K.model ≃ₗ[ℂ] Effective D.actionHol := by
  refine LinearEquiv.ofBijective (lieQuotient D) ⟨?_,?_⟩
  · intro v w h
    apply sub_eq_zero.mp
    apply zero_orbit_velocity D
    intro y
    have hz : signedAction D (v-w) = 0 := by
      change tauHat0 D.actionHol (lieQuotient D (v-w)) = 0
      rw [map_sub,h,sub_self,map_zero]
    have he := signedAction_apply D (v-w) y
    rw [hz] at he
    exact neg_eq_zero.mp he.symm
  · exact (LinearMap.ker (tau0 D.actionHol)).mkQ_surjective

/-- The adjoint frame change is the differential of conjugation by q(g). -/
def adChange (D : EffectivePresentation G K Y)
    (g : G.carrier) (v : K.model) : K.model :=
  let k := D.q g
  let e := chartAt K.model (1 : K.carrier)
  fderiv ℂ (fun z => e (k * e.symm z * k⁻¹)) (e 1) v

/-- The quotient representation in Lemma 2.35 is Ad(q(g)) in the
Lie algebra coordinates of the effective group. -/
theorem adChange_coordinates (D : EffectivePresentation G K Y)
    [FiniteDimensional ℂ (H0 Y)] (g : G.carrier) (v : K.model) :
    (effectiveRep D.groupHol D.actionHol).1 (D.q g) (lieCoordinates D v) =
      lieCoordinates D (adChange D g v) := by
  let k := D.q g
  let e := chartAt K.model (1 : K.carrier)
  have h := effectiveAction_quotient D.groupHol D.actionHol k v
  refine h.trans ?_
  first
  | rfl
  | change lieCoordinates D
        (fderiv ℂ (fun z => e (k * (e.symm z * k⁻¹))) (e 1) v) =
      lieCoordinates D
        (fderiv ℂ (fun z => e (k * e.symm z * k⁻¹)) (e 1) v)
    simp only [mul_assoc]

def fieldChange (D : EffectivePresentation G K Y)
    [FiniteDimensional ℂ (H0 Y)] (g : G.carrier) (Z : H0 Y) : H0 Y :=
  (fieldRep D.groupHol D.actionHol).1 (D.q g) Z

end LieCoordinates

section Evaluations

variable {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem separate (v : V) (h : ∀ l : V →ₗ[ℂ] ℂ, l v = 0) : v = 0 := by
  let b := Module.finBasis ℂ V
  apply b.repr.injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  exact h (b.coord i)

private theorem represent_dual (m : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ) :
    ∃ v : V, ∀ l : V →ₗ[ℂ] ℂ, l v = m l := by
  let b := Module.finBasis ℂ V
  refine ⟨∑ i, m (b.coord i) • b i,?_⟩
  intro l
  have h : (∑ i, l (b i) • b.coord i) = l := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    calc
      _ = ∑ i, b.repr x i • l (b i) := by
        apply Finset.sum_congr rfl
        intro i _
        change l (b i) * b.repr x i = b.repr x i * l (b i)
        exact mul_comm _ _
      _ = l x := by
        simpa only [map_sum,map_smul] using congrArg l (b.sum_repr x)
  calc
    _ = m (∑ i, l (b i) • b.coord i) := by
      simp only [map_sum,map_smul]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    _ = m l := congrArg m h

def evaluateField (Y : ComplexManifold.{u}) (y : Y.carrier) : H0 Y →ₗ[ℂ] Y.model where
  toFun Z := Z.val y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem evaluation_span (Y : ComplexManifold.{u}) [FiniteDimensional ℂ (H0 Y)]
    (T : Submodule ℂ (H0 Y →ₗ[ℂ] ℂ))
    (hT : ∀ (y : Y.carrier) (a : Y.model →ₗ[ℂ] ℂ), a.comp (evaluateField Y y) ∈ T)
    (l : H0 Y →ₗ[ℂ] ℂ) : l ∈ T := by
  have hq : T.mkQ l = 0 := by
    apply separate
    intro m
    obtain ⟨Z,hZ⟩ := represent_dual (m.comp T.mkQ)
    have hz : Z = 0 := by
      apply Subtype.ext
      funext y
      change Z.val y = (0 : Y.model)
      apply separate
      intro a
      have hk : T.mkQ (a.comp (evaluateField Y y)) = 0 := by
        change a.comp (evaluateField Y y) ∈ LinearMap.ker T.mkQ
        rw [Submodule.ker_mkQ]
        exact hT y a
      change (a.comp (evaluateField Y y)) Z = 0
      rw [hZ]
      change m (T.mkQ (a.comp (evaluateField Y y))) = 0
      rw [hk,map_zero]
    change (m.comp T.mkQ) l = 0
    rw [← hZ l,hz,map_zero]
  change l ∈ LinearMap.ker T.mkQ at hq
  rwa [Submodule.ker_mkQ] at hq

/-- Finite evaluations test real smoothness and complex holomorphicity
of families of holomorphic vector fields. -/
theorem finiteTests (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    {Y : ComplexManifold.{u}} [FiniteDimensional ℂ (H0 Y)]
    (u : A → H0 Y) (x : A)
    (h : ∀ (y : Y.carrier) (a : Y.model →ₗ[ℂ] ℂ),
      ContDiffAt 𝕜 ∞ (fun z => a ((u z).val y)) x)
    (l : H0 Y →ₗ[ℂ] ℂ) : ContDiffAt 𝕜 ∞ (fun z => l (u z)) x := by
  let T : Submodule ℂ (H0 Y →ₗ[ℂ] ℂ) :=
    { carrier := {b | ContDiffAt 𝕜 ∞ (fun z => b (u z)) x}
      zero_mem' := by
        change ContDiffAt 𝕜 ∞ (fun _ : A => (0 : ℂ)) x
        exact contDiffAt_const
      add_mem' := by
        intro b c hb hc
        change ContDiffAt 𝕜 ∞ (fun z => b (u z)) x at hb
        change ContDiffAt 𝕜 ∞ (fun z => c (u z)) x at hc
        exact hb.add hc
      smul_mem' := by
        intro c b hb
        change ContDiffAt 𝕜 ∞ (fun z => b (u z)) x at hb
        change ContDiffAt 𝕜 ∞ (fun z => c * b (u z)) x
        exact (show ContDiffAt 𝕜 ∞ (fun _ : A => c) x from contDiffAt_const).mul hb }
  exact evaluation_span Y T (fun y a => h y a) l

/-- Read a tangent field in a fixed chart of Y. -/
def fieldInChart (Y : ComplexManifold.{u}) (y : Y.carrier) (z : Y.model) :
    H0 Y →ₗ[ℂ] Y.model :=
  let t := (chartAt Y.model y).symm z
  (fderiv ℂ (fun w => (chartAt Y.model y) ((chartAt Y.model t).symm w))
    ((chartAt Y.model t) t)).toLinearMap.comp (evaluateField Y t)

private theorem fieldInChart_center (Y : ComplexManifold.{u}) (y : Y.carrier)
    (Z : H0 Y) : fieldInChart Y y ((chartAt Y.model y) y) Z = Z.val y := by
  let e := chartAt Y.model y
  have he : y ∈ e.source := mem_chart_source _ _
  have eq : (fun z => e (e.symm z)) =ᶠ[𝓝 (e y)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source he)] with z hz
    exact e.right_inv hz
  have hd : HasFDerivAt (fun z => e (e.symm z))
      (ContinuousLinearMap.id ℂ Y.model) (e y) :=
    (hasFDerivAt_id _).congr_of_eventuallyEq eq
  change fderiv ℂ (fun w => e ((chartAt Y.model (e.symm (e y))).symm w))
    ((chartAt Y.model (e.symm (e y))) (e.symm (e y))) (Z.val (e.symm (e y))) = _
  rw [e.left_inv he]
  change fderiv ℂ (fun w => e (e.symm w)) (e y) (Z.val y) = _
  rw [hd.fderiv]
  rfl

/-- The finite-evaluation identification of the holomorphic vertical
direct image in principal product charts. The reverse implication
expands the family in a finite basis of holomorphic fields. -/
theorem jointVertical_iff {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {Y : ComplexManifold.{u}} [FiniteDimensional ℂ (H0 Y)] (u : A → H0 Y) (x : A) :
    (∀ y : Y.carrier, ContDiffAt ℂ ∞
      (fun p : A × Y.model => fieldInChart Y y p.2 (u p.1))
      (x,(chartAt Y.model y) y)) ↔
    ∀ l : H0 Y →ₗ[ℂ] ℂ, ContDiffAt ℂ ∞ (fun z => l (u z)) x := by
  constructor
  · intro h l
    refine finiteTests ℂ u x ?_ l
    intro y a
    have hp : ContDiffAt ℂ ∞ (fun z : A => (z,(chartAt Y.model y) y)) x :=
      contDiffAt_id.prodMk contDiffAt_const
    have hpre := complex_comp_at hp (h y)
    have hj : ContDiffAt ℂ ∞
        (fun z => fieldInChart Y y ((chartAt Y.model y) y) (u z)) x := hpre
    have he : ContDiffAt ℂ ∞ (fun z => (u z).val y) x := by
      simpa only [fieldInChart_center] using hj
    exact a.toContinuousLinearMap.contDiff.contDiffAt.comp x he
  · intro h y
    let I := Fin (Module.finrank ℂ (H0 Y))
    let b := Module.finBasis ℂ (H0 Y)
    let z₀ := (chartAt Y.model y) y
    let a : I → A × Y.model → Y.model := fun i p =>
      b.coord i (u p.1) • fieldInChart Y y p.2 (b i)
    have hi (i : I) : ContDiffAt ℂ ∞ (a i) (x,z₀) := by
      have hf : ContDiffAt ℂ ∞ (fun z => fieldInChart Y y z (b i)) z₀ :=
        (b i).property y
      have hfst : ContDiffAt ℂ ∞ (fun p : A × Y.model => p.1) (x,z₀) :=
        contDiff_fst.contDiffAt
      have hsnd : ContDiffAt ℂ ∞ (fun p : A × Y.model => p.2) (x,z₀) :=
        contDiff_snd.contDiffAt
      have h₁ := complex_comp_at hfst (h (b.coord i))
      have h₂ := complex_comp_at hsnd hf
      exact h₁.smul h₂
    have eq : (fun p : A × Y.model => fieldInChart Y y p.2 (u p.1)) =
        fun p => ∑ i : I, a i p := by
      funext p
      change fieldInChart Y y p.2 (u p.1) =
        ∑ i : Fin (Module.finrank ℂ (H0 Y)),
          b.repr (u p.1) i • fieldInChart Y y p.2 (b i)
      simpa only [map_sum,map_smul] using
        (congrArg (fieldInChart Y y p.2) (b.sum_repr (u p.1))).symm
    rw [eq]
    have hs (J : Finset I) : ContDiffAt ℂ ∞ (fun p => ∑ i ∈ J, a i p) (x,z₀) := by
      induction J using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact contDiffAt_const
      | @insert i J hJ ih =>
        simp only [Finset.sum_insert hJ]
        exact (hi i).add ih
    exact hs Finset.univ

end Evaluations

end NzLean.HolomorphicConnections.RetractEffectiveDolbeaultPrimitives
end
