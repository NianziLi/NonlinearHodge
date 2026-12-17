import ComplexFiberBundle.Geometry.HodgeVariation.RelativeHorizontalFramesOnADisc
import ComplexFiberBundle.Geometry.HodgeVariation.FlatConnectionFamilies
import ComplexFiberBundle.Geometry.HodgeVariation.AdaptedCurveCoordinates

noncomputable section
open Set Filter Metric
open scoped Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G V E : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {e : OpenPartialHomeomorph G V}

/-- The right logarithmic derivative of a horizontal frame is minus
the coefficient of the connection in the reference frame. -/
def HorizontalAt (e : OpenPartialHomeomorph G V) (α : ℂ → V) (u : ℂ → G)
    (z : ℂ) : Prop :=
  HasDerivAt (fun s : ℂ => e (u s * (u z)⁻¹)) (-α z) z

theorem constant_horizontal (e : OpenPartialHomeomorph G V) (g : G) (z : ℂ) :
    HorizontalAt e (fun _ => 0) (fun _ => g) z := by
  unfold HorizontalAt
  rw [neg_zero]
  exact hasDerivAt_const _ _

theorem HolomorphicGroupLift.const (L : ComplexLieChart e) (x : E) (g : G) :
    HolomorphicGroupLift e x (fun _ => g) := by
  refine Eventually.of_forall fun p => ⟨?_,differentiableAt_const _⟩
  rw [mul_inv_cancel]
  exact L.atlas.1

theorem HolomorphicGroupLift.congr {x : E} {f g : E → G}
    (hf : HolomorphicGroupLift e x f) (h : f =ᶠ[𝓝 x] g) :
    HolomorphicGroupLift e x g := by
  have hchart : rightChartRep e (g x) g =ᶠ[𝓝 x] rightChartRep e (f x) f := by
    filter_upwards [h] with t ht
    simp only [rightChartRep,ht,h.self_of_nhds]
  filter_upwards [hf,h,eventually_eventually_nhds.mpr hchart] with t ht eq he
  refine ⟨?_,ht.2.congr_of_eventuallyEq he⟩
  rw [← eq,← h.self_of_nhds]
  exact ht.1

variable [IsTopologicalGroup G]

theorem HolomorphicGroupLift.continuousAt {x : E} {f : E → G}
    (hf : HolomorphicGroupLift e x f) : ContinuousAt f x := by
  have h₁ : ContinuousAt e.symm (rightChartRep e (f x) f x) :=
    e.symm.continuousAt (e.map_source hf.self_of_nhds.1)
  have h₂ := hf.self_of_nhds.2.continuousAt
  have hc : ContinuousAt (fun t => e.symm (rightChartRep e (f x) f t) * f x) x :=
    (h₁.comp h₂).mul continuousAt_const
  apply hc.congr
  filter_upwards [hf] with t ht
  rw [rightChartRep,e.left_inv ht.1,inv_mul_cancel_right]

omit [IsTopologicalGroup G] in
theorem constant_change_horizontal (L : ComplexLieChart e) (a : G)
    {u : ℂ → G} {φ : ℂ → ℂ} {z : ℂ}
    (hu : HolomorphicGroupLift e (φ z) u) (hφ : DifferentiableAt ℂ φ z)
    (hd : HorizontalAt e (fun _ => 0) u (φ z)) :
    HorizontalAt e (fun _ => 0) (fun s => a * u (φ s)) z := by
  unfold HorizontalAt at hd ⊢
  rw [neg_zero] at hd ⊢
  let k := u (φ z)
  let v := fun s => e (u (φ s) * k⁻¹)
  have hv : HasDerivAt v 0 z := by
    have hh := hd.scomp z hφ.hasDerivAt
    rw [smul_zero] at hh
    exact hh
  let p : ℂ → V × V := fun s => (e 1,v s)
  have hp : HasDerivAt p 0 z := (hasDerivAt_const z (e 1)).prodMk hv
  have hpz : p z = (e 1,e 1) := by simp only [p,v,k,mul_inv_cancel]
  have hM : DifferentiableAt ℂ (binaryInRightCharts e (fun a b => a * b) a k) (p z) := by
    rw [hpz]
    exact (L.mul a k).self_of_nhds.2
  have h := hM.hasFDerivAt.comp_hasDerivAt z hp
  rw [map_zero] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hφ.continuousAt.eventually hu] with t ht
  simp only [Function.comp_apply,binaryInRightCharts,p,v,e.left_inv L.atlas.1,one_mul]
  rw [e.left_inv (show u (φ t) * k⁻¹ ∈ e.source from ht.1),inv_mul_cancel_right]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]

/-- A single ambient holomorphic solution valid on a product of balls,
before restriction to any analytic parameter locus. -/
theorem exists_horizontal_on_product (L : ComplexLieChart e)
    (α : ℂ × E → V) {t : E}
    (hα : ∀ᶠ p in 𝓝 ((0 : ℂ),t), DifferentiableAt ℂ α p) :
    ∃ r > 0, ∃ δ > 0, ∃ f : ℂ × E → G,
      (∀ v ∈ ball t δ, f (0,v) = 1) ∧
      ∀ z ∈ ball (0 : ℂ) r, ∀ v ∈ ball t δ,
        HolomorphicGroupLift e (z,v) f ∧
        HorizontalAt e (fun s => α (s,v)) (fun s => f (s,v)) z := by
  obtain ⟨U,hsub,ho,ht⟩ := _root_.mem_nhds_iff.mp hα
  have da : DifferentiableOn ℂ α U := fun _ hu => (hsub hu).differentiableWithinAt
  obtain ⟨r,hr,δ,hδ,f,_,hm,hf,hi,hd⟩ := exists_right_log_solution_with_parameters
    e L.atlas.1 L.centered L.product_at_identity α ho da ht
  refine ⟨r,hr,δ,hδ,f,hi,?_⟩
  intro z hz v hv
  refine ⟨HolomorphicGroupLift.of_chart L.atlas 1 ?_,hd z hz v hv⟩
  have hU : IsOpen (ball (0 : ℂ) r ×ˢ ball t δ) := isOpen_ball.prod isOpen_ball
  filter_upwards [hU.mem_nhds (show (z,v) ∈ _ from ⟨hz,hv⟩)] with p hp
  have eq : rightChartRep e 1 f = e ∘ f := by
    funext x
    simp [rightChartRep]
  rw [inv_one,mul_one,eq]
  exact ⟨hm hp,hf.differentiableAt (hU.mem_nhds hp)⟩

/-- The left quotient of two local solutions at one parameter is locally
constant. Use a dummy parameter to specialize the relative equation. -/
theorem horizontal_relative_constant (L : ComplexLieChart e)
    {α : ℂ → V} {z : ℂ} {g f : ℂ → G}
    (hg : HolomorphicGroupLift e z g) (hf : HolomorphicGroupLift e z f)
    (dg : ∀ᶠ w in 𝓝 z, HorizontalAt e α g w)
    (df : ∀ᶠ w in 𝓝 z, HorizontalAt e α f w) :
    ∀ᶠ w in 𝓝 z, (g w)⁻¹ * f w = (g z)⁻¹ * f z := by
  let p := (z,(0 : ℂ))
  let a := fun _ : ℂ => (0 : ℂ)
  have lift (u : ℂ → G) (du : ∀ᶠ w in 𝓝 z, HorizontalAt e α u w) :
      HorizontalInFrame e a p (α ∘ Prod.fst) (u ∘ Prod.fst) := by
    refine ⟨fun _ => 0,?_⟩
    filter_upwards [(continuous_fst.tendsto p).eventually du] with w hw
    refine ⟨differentiableAt_const _,?_⟩
    rw [show (0 : ℂ →L[ℂ] V) (a w.2) = 0 from rfl,add_zero]
    exact hw
  let H := fun s => (g s)⁻¹ * f s
  have hol : HolomorphicGroupLift e z H :=
    HolomorphicGroupLift.binary (op := fun a b : G => a⁻¹ * b) L.leftDiv hg hf
  have dz := HorizontalInFrame.relative_zero L
    (hg.precomp Prod.fst differentiable_fst (y := p) rfl)
    (hf.precomp Prod.fst differentiable_fst (y := p) rfl) (lift g dg) (lift f df)
  have eq := disc_germ_eq_center_mod_parameter_ideal a _ z 0 dz
  have line : Continuous (fun w : ℂ => (w,(0 : ℂ))) := continuous_id.prodMk continuous_const
  filter_upwards [(line.continuousAt (x := z)).eventually eq.near,hol] with w hw h
  have ev : e (H w * (H z)⁻¹) = e (H z * (H z)⁻¹) := hw.eq_at rfl
  exact mul_right_cancel (e.injOn h.1 hol.self_of_nhds.1 ev)

namespace DeRhamCharts
variable {d n : ℕ}

/-- Right translates of the identity chart give a holomorphic atlas
with the prescribed group law. -/
def LieCharts.ofComplex (e : OpenPartialHomeomorph G (Coord d)) (L : ComplexLieChart e) :
    LieCharts G where
  dim := d
  coord g := (Homeomorph.mulRight g⁻¹).transOpenPartialHomeomorph e
  mem g := by
    change g * g⁻¹ ∈ e.source
    rw [mul_inv_cancel]
    exact L.atlas.1
  compatible g h := by
    intro z hz
    change z ∈ e.target ∧ e.symm z * (g⁻¹)⁻¹ * h⁻¹ ∈ e.source at hz
    change DifferentiableWithinAt ℂ (fun u => e (e.symm u * (g⁻¹)⁻¹ * h⁻¹)) _ z
    rw [inv_inv] at hz ⊢
    have hg : e.symm z * g * g⁻¹ ∈ e.source := by
      rw [mul_inv_cancel_right]
      exact e.map_target hz.1
    have hf := (L.atlas.2 g h (e.symm z * g) hg hz.2).self_of_nhds
    rw [mul_inv_cancel_right,e.right_inv hz.1] at hf
    exact hf.differentiableWithinAt
  contMul := continuous_mul
  contInv := continuous_inv
  holMul g h := by
    change DifferentiableAt ℂ (fun z : Coord d × Coord d =>
      e (e.symm z.1 * (g⁻¹)⁻¹ * (e.symm z.2 * (h⁻¹)⁻¹) * (g*h)⁻¹))
      (e (g * g⁻¹),e (h * h⁻¹))
    rw [mul_inv_cancel,mul_inv_cancel]
    simp only [inv_inv]
    exact (L.mul g h).self_of_nhds.2
  holInv g := by
    change DifferentiableAt ℂ (fun z => e ((e.symm z * (g⁻¹)⁻¹)⁻¹ * (g⁻¹)⁻¹))
      (e (g*g⁻¹))
    rw [mul_inv_cancel]
    have hf := (L.leftDiv g 1).self_of_nhds.2
    have lc : DifferentiableAt ℂ (fun z => (z,e 1)) (e 1) :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    have hd := hf.comp (f := fun z => (z,e 1)) (e 1) lc
    simp only [Function.comp_def,binaryInRightCharts,e.left_inv L.atlas.1,mul_one] at hd
    simp only [inv_inv] at hd ⊢
    exact hd

theorem lieNear_ofComplex_iff {e : OpenPartialHomeomorph G (Coord d)}
    (L : ComplexLieChart e) (u : Coord n → G) (x : Coord n) :
    LieNear (LieCharts.ofComplex e L) u x ↔ HolomorphicGroupLift e x u := by
  constructor
  · intro h
    have hs : u x * (u x)⁻¹ ∈ e.source := by
      rw [mul_inv_cancel]
      exact L.atlas.1
    have hc : ContinuousAt (fun p => u p * (u x)⁻¹) x :=
      h.self_of_nhds.1.mul continuousAt_const
    filter_upwards [h,hc (e.open_source.mem_nhds hs)] with p hp hx
    have hm : u p * (u p)⁻¹ ∈ e.source := by
      rw [mul_inv_cancel]
      exact L.atlas.1
    have hd : DifferentiableAt ℂ (rightChartRep e (u p) u) p := hp.2
    refine ⟨hx,?_⟩
    apply ((L.atlas.2 (u p) (u x) (u p) hm hx).self_of_nhds.comp p hd).congr_of_eventuallyEq
    have hu : ContinuousAt (fun t => u t * (u p)⁻¹) p := hp.1.mul continuousAt_const
    filter_upwards [hu (e.open_source.mem_nhds hm)] with t ht
    simp only [Function.comp_apply,rightChartRep,e.left_inv ht,inv_mul_cancel_right]
  · intro h
    filter_upwards [HolomorphicGroupLift.near L.atlas h] with p hp
    exact ⟨hp.continuousAt,hp.self_of_nhds.2⟩

end DeRhamCharts
end ComplexFiberBundle.Geometry.HodgeVariation

noncomputable section

open Set Filter Metric
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
  {f : X → S} {P : Parameter} {b : P.Pts → S}

/-- A principal bundle is written in local sections, using arbitrary
pointwise identifications of the torsors with the group. The change of
sections has a joint holomorphic extension in relative and parameter
coordinates. The connection is given by the coefficients of its
relative one-form, with the differential change-of-chart law: the
transition carries horizontal tangent vectors to horizontal tangent
vectors. On curves there is no nonzero relative two-form. -/
structure DifferentialAtlas (e : OpenPartialHomeomorph G (Coord d))
    (R : AdaptedSurface f P b) where
  frame : Incidence f P b → Incidence f P b → G
  coeff : Incidence f P b → ℂ × Coord P.dim → Coord d
  regular : ∀ i, ∀ᶠ p in 𝓝 ((0 : ℂ),i.val.1.val), DifferentiableAt ℂ (coeff i) p
  change : ∀ i, ∀ᶠ j in 𝓝 i,
    ∃ T : ℂ × Coord P.dim → G, HolomorphicGroupLift e (0,j.val.1.val) T ∧
      (∀ᶠ q in 𝓝 ((0 : ℂ),j.val.1), frame i ((R.chart j).symm q) =
        frame j ((R.chart j).symm q) * T (q.1,q.2.val)) ∧
      ∀ᶠ q in 𝓝 ((0 : ℂ),j.val.1),
        let φ := fun z : ℂ => (R.chart i ((R.chart j).symm (z,q.2))).1
        ∀ u : ℂ → G, HolomorphicGroupLift e (φ q.1) u →
          HorizontalAt e (fun z => coeff i (z,q.2.val)) u (φ q.1) →
          HorizontalAt e (fun z => coeff j (z,q.2.val))
            (fun z => T (z,q.2.val) * u (φ z)) q.1

namespace DifferentialAtlas

theorem basic {V : Type*} [TopologicalSpace V] {Y : Type*}
    (g : ℂ × V → Y) (t : V)
    (h : ∀ᶠ p in 𝓝 ((0 : ℂ),t), ∀ᶠ z in 𝓝 p.1, g (z,p.2) = g p) :
    ∀ᶠ p in 𝓝 ((0 : ℂ),t), g p = g (0,p.2) := by
  obtain ⟨u,hu,v,hv,huv⟩ := mem_nhds_prod_iff.mp (eventually_iff.mp h)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [mem_nhds_prod_iff.mpr
    ⟨_,ball_mem_nhds (0:ℂ) hr,_,hv,Set.Subset.rfl⟩] with p hp
  have hloc (x : ℂ) (hx : x ∈ ball (0:ℂ) r) :
      ∀ᶠ z in 𝓝 x, g (z,p.2) = g (x,p.2) :=
    huv (show (x,p.2) ∈ u ×ˢ v from ⟨hr' hx,hp.2⟩)
  exact (convex_ball (0:ℂ) r).isPreconnected.induction₂
    (fun x y => g (y,p.2) = g (x,p.2))
    (fun x hx => (hloc x hx).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ h₁ h₂ => h₂.trans h₁)
    (fun _ _ _ _ h₁ => h₁.symm) (mem_ball_self hr) hp.1

omit [IsTopologicalGroup G] in
theorem congr_horizontal {a : ℂ → Coord d} {g h : ℂ → G} {z : ℂ}
    (hg : HorizontalAt e a g z) (he : h =ᶠ[𝓝 z] g) :
    HorizontalAt e a h z := by
  unfold HorizontalAt at *
  apply hg.congr_of_eventuallyEq
  filter_upwards [he] with t ht
  rw [ht,he.self_of_nhds]

variable {R : AdaptedSurface f P b} 

/-- Ambient local fundamental solutions, before restricting to the
possibly singular parameter locus. -/
structure Solution (D : DifferentialAtlas e R) where
  value : Incidence f P b → ℂ × Coord P.dim → G
  solved : ∀ i, ∀ᶠ p in 𝓝 ((0 : ℂ),i.val.1.val),
    HolomorphicGroupLift e p (value i) ∧
    HorizontalAt e (fun z => D.coeff i (z,p.2)) (fun z => value i (z,p.2)) p.1

omit [TopologicalSpace S] in
theorem solvable (L : ComplexLieChart e) (D : DifferentialAtlas e R) :
    Nonempty (Solution D) := by
  choose r hr δ hδ H _ hH using
    fun i => exists_horizontal_on_product L (D.coeff i) (D.regular i)
  refine ⟨⟨H,fun i => ?_⟩⟩
  filter_upwards [mem_nhds_prod_iff.mpr
    ⟨_,ball_mem_nhds (0:ℂ) (hr i),_,ball_mem_nhds i.val.1.val (hδ i),Set.Subset.rfl⟩]
    with p hp
  exact hH i _ hp.1 _ hp.2

variable {D : DifferentialAtlas e R}

def Solution.sectionAt (H : Solution D) (i y : Incidence f P b) : G :=
  D.frame i y * H.value i ((R.chart i y).1,y.val.1.val)

omit [IsTopologicalGroup G] in
theorem restrict_hol {u : ℂ × Coord P.dim → G} {p : ℂ × Coord P.dim}
    (h : HolomorphicGroupLift e p u) :
    HolomorphicGroupLift e p.1 (fun z => u (z,p.2)) :=
  h.precomp (fun z : ℂ => (z,p.2)) (by fun_prop) rfl

omit [TopologicalSpace S] in
theorem restricted_change {i j : Incidence f P b}
    (hi : j ∈ (R.chart i).source) :
    ∃ φ : ℂ × Coord P.dim → ℂ,
      (∀ᶠ p in 𝓝 ((0:ℂ),j.val.1.val), DifferentiableAt ℂ φ p) ∧
      (∀ᶠ q in 𝓝 ((0:ℂ),j.val.1), (R.chart i ((R.chart j).symm q)).1 = φ (q.1,q.2.val)) ∧
      φ (0,j.val.1.val) = (R.chart i j).1 := by
  have hc : (R.chart j).symm (0,j.val.1) = j := by
    rw [← R.center j,(R.chart j).left_inv (R.mem j)]
  have ht : ((0:ℂ),j.val.1) ∈ (R.chart j).target := by
    rw [← R.center j]
    exact (R.chart j).map_source (R.mem j)
  obtain ⟨φ,hφ,h⟩ := R.transition j i ht (by rwa [hc])
  refine ⟨φ,hφ,h,?_⟩
  rw [← h.self_of_nhds,hc]

theorem ambientParam {t : P.Pts} :
    Tendsto (fun q : ℂ × P.Pts => (q.1,q.2.val)) (𝓝 (0,t)) (𝓝 (0,t.val)) :=
  (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt


omit [TopologicalSpace S] in
/-- The quotient of two horizontal sections is pulled back from the base.
In particular it is holomorphic across singularities of the test locus,
as the restriction of the ambient solution evaluated at zero. -/
theorem Solution.basic_overlap (L : ComplexLieChart e) (H : Solution D)
    (i : Incidence f P b) :
    ∀ᶠ j in 𝓝 i, ∃ u : Coord P.dim → G,
      LieNear (LieCharts.ofComplex e L) u j.val.1.val ∧
      ∀ᶠ w in 𝓝 j, H.sectionAt i w = H.sectionAt j w * u w.val.1.val := by
  have hc : ContinuousAt
      (fun j : Incidence f P b => ((R.chart i j).1,j.val.1.val)) i :=
    ((R.chart i).continuousAt (R.mem i)).fst.prodMk_nhds
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).continuousAt
  have hs : Tendsto (fun j : Incidence f P b => ((R.chart i j).1,j.val.1.val))
      (𝓝 i) (𝓝 (0,i.val.1.val)) := by
    simpa only [ContinuousAt,R.center] using hc
  filter_upwards [D.change i,(R.chart i).open_source.eventually_mem (R.mem i),
      hs.eventually (eventually_eventually_nhds.mpr (H.solved i))] with j hj hi hI
  obtain ⟨T,hT,hg,hd⟩ := hj
  obtain ⟨φ,hφ,hφ',hφ₀⟩ := restricted_change hi
  let c := fun p : ℂ × Coord P.dim => (φ p,p.2)
  let p₀ := ((0:ℂ),j.val.1.val)
  have dc : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℂ c p :=
    hφ.mono fun _ hp => hp.prodMk differentiableAt_snd
  have hI' : ∀ᶠ p in 𝓝 p₀, HolomorphicGroupLift e (c p) (H.value i) ∧
      HorizontalAt e (fun z => D.coeff i (z,p.2)) (fun z => H.value i (z,p.2)) (φ p) := by
    have hcont : Tendsto c (𝓝 p₀) (𝓝 ((R.chart i j).1,j.val.1.val)) := by
      simpa only [ContinuousAt,c,p₀,hφ₀] using dc.self_of_nhds.continuousAt
    exact hcont.eventually hI
  let g := fun p => T p * H.value i (c p)
  let u := fun p => (H.value j p)⁻¹ * g p
  have hol : HolomorphicGroupLift e p₀ g :=
    HolomorphicGroupLift.binary (op := (· * ·)) L.mul hT
      (hI'.self_of_nhds.1.local_precomp c rfl dc)
  have holu : HolomorphicGroupLift e p₀ u :=
    HolomorphicGroupLift.binary (op := fun x y : G => x⁻¹ * y)
      L.leftDiv (H.solved j).self_of_nhds.1 hol
  have hg' : ∀ᶠ q in 𝓝 ((0:ℂ),j.val.1),
      HorizontalAt e (fun z => D.coeff j (z,q.2.val))
        (fun z => g (z,q.2.val)) q.1 := by
    filter_upwards [hd,eventually_eventually_nhds.mpr hφ',
      ambientParam.eventually hI'] with q hq hq' hq''
    let ψ := fun z : ℂ => (R.chart i ((R.chart j).symm (z,q.2))).1
    have he : ∀ᶠ z in 𝓝 q.1, ψ z = φ (z,q.2.val) :=
      (show ContinuousAt (fun z : ℂ => (z,q.2)) q.1 by fun_prop).eventually hq'
    have hψ : ψ q.1 = φ (q.1,q.2.val) := he.self_of_nhds
    have hz := hq (fun z => H.value i (z,q.2.val))
    change HolomorphicGroupLift e (ψ q.1) _ → HorizontalAt e _ _ (ψ q.1) → _ at hz
    rw [hψ] at hz
    apply congr_horizontal (hz (restrict_hol hq''.1) hq''.2)
    filter_upwards [he] with z e₁
    simp only [g,c,← e₁,ψ]
  have hlocal : ∀ᶠ q in 𝓝 ((0:ℂ),j.val.1),
      ∀ᶠ z in 𝓝 q.1, u (z,q.2.val) = u (q.1,q.2.val) := by
    filter_upwards [ambientParam.eventually (eventually_eventually_nhds.mpr (H.solved j)),
      eventually_eventually_nhds.mpr hg',ambientParam.eventually
        (HolomorphicGroupLift.near L.atlas hol)] with q hj hgq hgg
    · apply horizontal_relative_constant L (restrict_hol hj.self_of_nhds.1)
        (restrict_hol hgg)
      · exact (show ContinuousAt (fun z : ℂ => (z,q.2.val)) q.1 by fun_prop).eventually
          (hj.mono (fun _ ht => ht.2))
      · exact (show ContinuousAt (fun z : ℂ => (z,q.2)) q.1 by fun_prop).eventually hgq
  have hre := basic (fun q : ℂ × P.Pts => u (q.1,q.2.val)) j.val.1 hlocal
  refine ⟨fun v => u (0,v),(lieNear_ofComplex_iff L _ _).mpr
    (holu.precomp (fun v => ((0:ℂ),v)) (by fun_prop) rfl),?_⟩
  have hj : Tendsto (R.chart j) (𝓝 j) (𝓝 (0,j.val.1)) := by
    rw [← R.center j]
    exact (R.chart j).continuousAt (R.mem j)
  filter_upwards [hj.eventually hg,hj.eventually hφ',hj.eventually hre,
    (R.chart j).open_source.eventually_mem (R.mem j)] with w hw hw' hw'' hws
  simp only [(R.chart j).left_inv hws,R.snd] at hw hw' hw''
  unfold sectionAt
  rw [hw,hw',← hw'',mul_assoc]
  simp only [u,g,c,mul_assoc,mul_inv_cancel_left]

end DifferentialAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
