import NonlinearBKNMorphism.Geometry.KahlerFibrations.LocalPoissonExtension
import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernMetricWithUnitaryLifts

noncomputable section

open Set Filter Topology
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson
open ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi.InducedOrbit
open ComplexFiberBundle.Geometry.Mabuchi.PotentialConnection
open Metric
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  {ι : Type*} {H : LineAtlas n Y ι}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An open component carries the induced complex atlas. Its coordinate
parametrizations give patches on the original space with identical domains. -/
private def ambientPatch (U : TopologicalSpace.Opens Y) (c : Patch n U) : Patch n Y where
  dom := c.dom
  param := Subtype.val ∘ c.param
  openDom := c.openDom
  openImage := by
    rw [Set.image_comp]
    exact U.2.isOpenMap_subtype_val _ c.openImage
  meas := measurable_subtype_coe.comp c.meas
  hol := fun x hx =>
    ((contMDiff_subtype_val (I := 𝓘(ℂ, Coord n)) (U := U) (n := 1) (c.param x)).mdifferentiableAt
      one_ne_zero).comp x (c.hol x hx)
  inverse := by
    obtain ⟨r,hr⟩ := c.inverse
    let R : Y → Coord n := Function.extend Subtype.val r 0
    have he : R ∘ (Subtype.val : U → Y) = r := Function.extend_comp Subtype.val_injective _ _
    refine ⟨R,fun x hx => ⟨?_,?_⟩⟩
    · exact (congrFun he (c.param x)).trans (hr x hx).1
    · apply (differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val R
        (c.param x)).mpr
      rw [he]
      exact (hr x hx).2

/-- We fix just one point on each component, without choosing an ordering
of the components. This also works for the empty manifold. -/
private def basepoint (y : Y) : Y :=
  Classical.choose (show (connectedComponent y).Nonempty from ⟨y,mem_connectedComponent⟩)

omit [MeasurableSpace Y] [BorelSpace Y] in
private lemma basepoint_mem (y : Y) : basepoint y ∈ connectedComponent y :=
  Classical.choose_spec (show (connectedComponent y).Nonempty from ⟨y,mem_connectedComponent⟩)

omit [MeasurableSpace Y] [BorelSpace Y] in
private lemma basepoint_eq {y z : Y} (h : z ∈ connectedComponent y) :
    basepoint z = basepoint y := by
  have he := connectedComponent_eq h
  unfold basepoint
  congr 1
  exact congrArg (fun S : Set Y => fun t => t ∈ S) he.symm

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
private lemma basepoint_near (c : Patch n Y) {x : Coord n} (hx : x ∈ c.dom) :
    ∀ᶠ z in 𝓝 x, basepoint (c.param z) = basepoint (c.param x) := by
  let : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace (Coord n) Y
  filter_upwards [(c.hol x hx).continuousAt (isOpen_connectedComponent.mem_nhds
    (mem_connectedComponent (x := c.param x)))] with z hz using basepoint_eq hz

variable [CompactSpace Y] [T2Space Y]

/-- Two Chern metrics in the same line atlas have a global difference of
weights. Subtracting its component constants leaves its curvature unchanged. -/
private lemma anchored_difference {Ω η : Forms n Y} (hΩ : Kahler Ω) (hΩ' : InChernClass H Ω)
    (hη : Kahler η) (hη' : InChernClass H η) :
    ∃ p : C(Y,ℝ), SmoothPotential (n := n) p ∧ (∀ y, p (basepoint y) = 0) ∧
      ∀ (c : Patch n Y) x, x ∈ c.dom → ∀ v w,
        η c x v w = Ω c x v w + 2 * ddc p c x v w := by
  obtain ⟨g,hg,eg⟩ := chern_metric hΩ hΩ'
  obtain ⟨f,hf,ef⟩ := chern_metric hη hη'
  choose s hs using H.cover
  let r := fun y => f (s y) y - g (s y) y
  let u := fun y => r y - r (basepoint y)
  have eu (i : ι) (c : Patch n Y) {x : Coord n} (hx : x ∈ c.dom) (hi : c.param x ∈ H.U i) :
      u ∘ c.param =ᶠ[𝓝 x] (f i ∘ c.param - g i ∘ c.param) - fun _ => r (basepoint (c.param x)) := by
    filter_upwards [basepoint_near c hx,(c.hol _ hx).continuousAt
      ((H.isOpen i).mem_nhds hi)] with z hz hi'
    change r (c.param z) - r (basepoint (c.param z)) =
      f i (c.param z) - g i (c.param z) - r (basepoint (c.param x))
    rw [hz]
    unfold r
    rw [hf.2 i _ _ hi' (hs _),hg.2 i _ _ hi' (hs _),add_sub_add_right_eq_sub]
  have hu (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
      ContDiffAt ℝ ∞ (u ∘ c.param) x := by
    obtain ⟨i,hi⟩ := H.cover (c.param x)
    exact (((hf.1 i c x hx hi).sub (hg.1 i c x hx hi)).sub contDiffAt_const).congr_of_eventuallyEq
      (eu i c hx hi)
  have hc : Continuous u := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    obtain ⟨c,_,hy⟩ := smoothPatchCover (n := n) y
    apply ((hu c _ (readSpec c hy).1).continuousAt.comp (readSpec c hy).2.2.continuousAt).congr
    filter_upwards [c.openImage.mem_nhds hy] with z hz using congrArg u (readSpec c hz).2.1
  let p : C(Y,ℝ) := ⟨fun y => u y / 2,hc.div_const _⟩
  have hp : SmoothPotential (n := n) p :=
    ⟨p.continuous,fun c x hx => ((hu c x hx).div_const 2).contDiffWithinAt⟩
  refine ⟨p,hp,?_,?_⟩
  · intro y
    change (r (basepoint y) - r (basepoint (basepoint y))) / 2 = 0
    rw [basepoint_eq (basepoint_mem y),sub_self,zero_div]
  intro c x hx v w
  have he : (2:ℝ) • (p : Y → ℝ) = u := by
    funext y
    change 2 * (u y / 2) = u y
    ring
  rw [← twice_ddc hp c x hx v w,he]
  obtain ⟨i,hi⟩ := H.cover (c.param x)
  let k := fun _ : Coord n => r (basepoint (c.param x))
  have hk : curvature k x v w = 0 := by
    have hd : fderiv ℝ k = 0 := by
      funext z
      exact (hasFDerivAt_const (𝕜 := ℝ) _ z).fderiv
    simp [curvature,hd]
  have h1 := hf.1 i c x hx hi
  have h2 := hg.1 i c x hx hi
  change η c x v w = Ω c x v w + curvature (u ∘ c.param) x v w
  have h12 : ContDiffAt ℝ ∞ (f i ∘ c.param - g i ∘ c.param) x := h1.sub h2
  rw [curvature_germ (eu i c hx hi)]
  change η c x v w = Ω c x v w + curvature ((f i ∘ c.param - g i ∘ c.param) - k) x v w
  rw [curvature_sub h12 (g := k) contDiffAt_const,curvature_sub h1 h2,hk,sub_zero]
  change η c x v w = Ω c x v w + (ddc (f i) c x v w - ddc (g i) c x v w)
  rw [ef i c x hx hi,eg i c x hx hi]
  ring

/-- A potential is unique up to constants on components, hence all its
spatial first derivatives are intrinsic. -/
theorem gradient_unique {Ω : Forms n Y} (hΩ : Kahler Ω) (u v : Y → ℝ)
    (hu : SmoothPotential (n := n) u) (hv : SmoothPotential (n := n) v)
    (he : ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ a b, ddc u c x a b = ddc v c x a b) :
    ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ a,
       fderiv ℝ (u ∘ c.param) x a = fderiv ℝ (v ∘ c.param) x a := by
  have h := (ClassGeometry.kernelFromKahler Ω hΩ (u - v) (smoothSub hu hv)).1.mp
    (fun c x hx a b => by rw [realDDC_sub hu hv c x hx a b,he c x hx a b,sub_self])
  let : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace (Coord n) Y
  intro c x hx a
  let r := (u - v) (c.param x)
  have e : (u ∘ c.param) =ᶠ[𝓝 x] fun z => r + (v ∘ c.param) z := by
    filter_upwards [(c.hol x hx).continuousAt (isOpen_connectedComponent.mem_nhds
      (mem_connectedComponent (x := c.param x)))] with z hz using
        sub_eq_iff_eq_add.mp (h _ _ hz)
  rw [e.fderiv_eq,fderiv_const_add]

variable {D S : Set E}

omit [CompactSpace Y] [T2Space Y] [BorelSpace Y] in
private lemma change_smooth (d c : Patch n Y) {z : Coord n}
    (hz : z ∈ d.dom) (hy : d.param z ∈ chartSet c) :
    ContDiffAt ℝ ∞ (changeParam d c) z := by
  apply NonlinearHodge.PaperGeometry.MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt
  filter_upwards [d.openDom.mem_nhds hz,(d.hol z hz).continuousAt
    (c.openImage.mem_nhds hy)] with w hw hw' using (transition_data d c hw hw').2.1

/- Extend a local formula after multiplying by a cutoff supported strictly
inside the ball of definition. -/
omit [CompactSpace Y] [BorelSpace Y] [FiniteDimensional ℝ E] in
private lemma smooth_weighted (hd : IsOpen D)
    (c : Patch n Y) {p : Coord n} {b : ℝ} (hi : ball p b ⊆ c.dom)
    (χ : ContDiffBump p) (hr : χ.rOut < b)
    (g : E × Coord n → ℝ) (hg : ContDiffOn ℝ ∞ g (D ×ˢ ball p b))
    (w : Y → ℝ) (hw : ∀ y ∈ chartSet c, w y = χ (reader c y))
    (hz : ∀ y ∉ chartSet c, w y = 0)
    (d : Patch n Y) :
    ContDiffOn ℝ ∞ (fun q : E × Coord n =>
      w (d.param q.2) * g (q.1, reader c (d.param q.2))) (D ×ˢ d.dom) := by
  let K := closedBall p χ.rOut
  have hk : K ⊆ ball p b := closedBall_subset_ball hr
  have hK : IsCompact (c.param '' K) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (fun z hz' => (c.hol z (hi (hk hz'))).continuousAt.continuousWithinAt)
  have hzero (y : Y) (hy : y ∉ c.param '' K) : w y = 0 := by
    by_cases hm : y ∈ chartSet c
    · rw [hw y hm]
      apply χ.zero_of_le_dist
      by_contra! h
      exact hy ⟨_,mem_closedBall.mpr h.le,(readSpec c hm).2.1⟩
    · exact hz y hm
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  by_cases hmem : d.param q.2 ∈ c.param '' K
  · obtain ⟨x,hx,ex⟩ := hmem
    have hy : d.param q.2 ∈ chartSet c := ⟨x,hi (hk hx),ex⟩
    have hx' : reader c (d.param q.2) ∈ ball p b := by
      rw [← ex,reader,(Classical.choose_spec (patchInverse c)).1 _ (hi (hk hx))]
      exact hk hx
    have hch : ContDiffAt ℝ ∞ (fun t : E × Coord n => reader c (d.param t.2)) q :=
      (change_smooth d c hq.2 hy).comp q contDiffAt_snd
    have hg' := (hg.contDiffAt ((hd.prod isOpen_ball).mem_nhds
      (show (q.1,reader c (d.param q.2)) ∈ D ×ˢ ball p b from ⟨hq.1,hx'⟩))).comp q
        (contDiffAt_fst.prodMk hch)
    apply ((χ.contDiff.contDiffAt.comp q hch).mul hg').congr_of_eventuallyEq
    filter_upwards [((d.hol _ hq.2).continuousAt.comp
      (continuousAt_snd (p := q))) (c.openImage.mem_nhds hy)] with t ht
    exact congrArg (· * g (t.1,reader c (d.param t.2))) (hw _ ht)
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [((d.hol _ hq.2).continuousAt.comp
      (continuousAt_snd (p := q))) (hK.isClosed.isOpen_compl.mem_nhds hmem)] with t ht
    exact mul_eq_zero_of_left (hzero _ ht) _

private lemma weighted_exists (hd : IsOpen D) (hi : S ⊆ D)
    {u : E → C(Y,ℝ)} (hu : ∀ q ∈ S, SmoothPotential (n := n) (u q))
    (hb : ∀ q ∈ S, ∀ y, u q (basepoint y) = 0)
    (A : Patch n Y → E → Coord n → ℝ)
    (hf : ∀ c, ContDiffOn ℝ ∞ (Function.uncurry (A c)) (D ×ˢ c.dom))
    (he : ∀ q ∈ S, ∀ c, ∀ z ∈ c.dom, A c q z = flatLaplace (u q ∘ c.param) z)
    (y : Y) :
    ∃ (w : Y → ℝ) (f : E → Y → ℝ),
      (∀ᶠ z in 𝓝 y, w z = 1) ∧ (∀ z, 0 ≤ w z) ∧
      (∀ d : Patch n Y, ContDiffOn ℝ ∞ (fun q : E × Coord n => w (d.param q.2)) (D ×ˢ d.dom)) ∧
      (∀ d : Patch n Y, ContDiffOn ℝ ∞
        (fun q : E × Coord n => f q.1 (d.param q.2)) (D ×ˢ d.dom)) ∧
      ∀ q ∈ S, ∀ z, f q z = w z * u q z := by
  classical
  let : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace (Coord n) Y
  let U : TopologicalSpace.Opens Y := ⟨connectedComponent y,isOpen_connectedComponent⟩
  have hU : IsClosed (U : Set Y) := isClosed_connectedComponent
  let : CompactSpace U := isCompact_iff_compactSpace.mp hU.isCompact
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp
    (isConnected_connectedComponent (x := y))
  let a : U := ⟨basepoint y,basepoint_mem y⟩
  let r : E → C(U,ℝ) := fun q => ⟨fun z => u q z,(u q).continuous.comp continuous_subtype_val⟩
  have hr (q : E) (hq : q ∈ S) : SmoothPotential (n := n) (r q) :=
    ⟨(r q).continuous,fun d => (hu q hq).2 (ambientPatch U d)⟩
  obtain ⟨c',p,hp,ep⟩ := patchCover (n := n) (⟨y,mem_connectedComponent⟩ : U)
  obtain ⟨b,hb',hsub,g,hg,eg⟩ := local_poisson_extension (u := r) a hd hi hr
    (fun q hq => hb q hq y) (fun d => A (ambientPatch U d))
    (fun d => hf (ambientPatch U d)) (fun q hq d => he q hq (ambientPatch U d)) c' p hp
  let c := ambientPatch U c'
  have e : c.param p = y := congrArg Subtype.val ep
  have hy : y ∈ chartSet c := ⟨p,hp,e⟩
  have er : reader c y = p := by
    rw [← e]
    exact (Classical.choose_spec (patchInverse c)).1 p hp
  let χ : ContDiffBump p := ⟨b/4,b/2,by positivity,by linarith⟩
  have hχ : χ.rOut < b := half_lt_self hb'
  let w : Y → ℝ := fun z => if z ∈ chartSet c then χ (reader c z) else 0
  have hw (z : Y) (hz : z ∈ chartSet c) : w z = χ (reader c z) := ite_eq_left hz
  have hz (z : Y) (hz : z ∉ chartSet c) : w z = 0 := ite_eq_right hz
  refine ⟨w,fun q z => w z * g (q,reader c z),?_,?_,?_,
    smooth_weighted hd c hsub χ hχ g hg w hw hz,?_⟩
  · have hn : closedBall p χ.rIn ∈ 𝓝 (reader c y) := by
      rw [er]
      exact closedBall_mem_nhds _ χ.rIn_pos
    filter_upwards [c.openImage.mem_nhds hy,(readSpec c hy).2.2.continuousAt hn] with z hm hn'
    exact (hw z hm).trans (χ.one_of_mem_closedBall hn')
  · intro z
    unfold w
    split
    · exact χ.nonneg
    · exact le_rfl
  · intro d
    apply (smooth_weighted hd c hsub χ hχ (fun _ => 1) contDiffOn_const w hw hz d).congr
    exact fun t _ => (mul_one _).symm
  · intro q hq z
    by_cases hm : z ∈ chartSet c
    · by_cases h : reader c z ∈ ball p b
      · have h' : g (q,reader c z) = u q (c.param (reader c z)) := eg q hq _ h
        rw [(readSpec c hm).2.1] at h'
        exact congrArg (w z * ·) h'
      · have h0 : w z = 0 := (hw _ hm).trans
          (χ.zero_of_le_dist (hχ.le.trans (not_lt.mp (mt mem_ball.mpr h))))
        simp only [h0,zero_mul]
    · simp only [hz z hm,zero_mul]

private lemma glue_extensions (hd : IsOpen D) (hi : S ⊆ D)
    {u : E → C(Y,ℝ)} (hu : ∀ q ∈ S, SmoothPotential (n := n) (u q))
    (hb : ∀ q ∈ S, ∀ y, u q (basepoint y) = 0)
    (A : Patch n Y → E → Coord n → ℝ)
    (hf : ∀ c, ContDiffOn ℝ ∞ (Function.uncurry (A c)) (D ×ˢ c.dom))
    (he : ∀ q ∈ S, ∀ c, ∀ z ∈ c.dom, A c q z = flatLaplace (u q ∘ c.param) z) :
    ∃ f : E → Y → ℝ, (∀ q ∈ D, SmoothPotential (n := n) (f q)) ∧
      (∀ d : Patch n Y, ContDiffOn ℝ ∞
        (fun q : E × Coord n => f q.1 (d.param q.2)) (D ×ˢ d.dom)) ∧
      ∀ q ∈ S, f q = u q := by
  classical
  choose w g h1 hw hws hgs hg using weighted_exists hd hi hu hb A hf he
  obtain ⟨t,_,hcover⟩ := isCompact_univ.elim_nhds_subcover
    (fun y => {z | w y z = 1}) (fun y _ => h1 y)
  let m := fun z => ∑ y ∈ t, w y z
  have hm (z : Y) : 0 < m z := by
    obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hcover (mem_univ z))
    change w y z = 1 at hy'
    exact Finset.sum_pos' (fun i _ => hw i z) ⟨y,hy,hy'.symm ▸ zero_lt_one⟩
  let f := fun q z => (∑ y ∈ t, g y q z) / m z
  have hs (d : Patch n Y) : ContDiffOn ℝ ∞
      (fun q : E × Coord n => f q.1 (d.param q.2)) (D ×ˢ d.dom) := by
    exact (ContDiffOn.sum (s := t) (fun i _ => hgs i d)).div
      (ContDiffOn.sum (s := t) (fun i _ => hws i d)) (fun q _ => (hm _).ne')
  refine ⟨f,?_,hs,?_⟩
  · intro q hq
    have hr (c : Patch n Y) : ContDiffOn ℝ ∞ (f q ∘ c.param) c.dom :=
      (hs c).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ h => ⟨hq,h⟩)
    refine ⟨continuous_iff_continuousAt.mpr ?_,hr⟩
    intro z
    obtain ⟨c,hz⟩ := patchCover (n := n) z
    have h := (hr c).continuousOn.continuousAt (c.openDom.mem_nhds (readSpec c hz).1)
    apply (h.comp (readSpec c hz).2.2.continuousAt).congr
    filter_upwards [c.openImage.mem_nhds hz] with z' hz' using congrArg (f q) (readSpec c hz').2.1
  · intro q hq
    funext z
    unfold f m
    simp only [fun y => hg y q hq z,← Finset.sum_mul]
    exact mul_div_cancel_left₀ _ (hm z).ne'

/-- A smooth family of Kähler representatives of the real first Chern
class admits jointly smooth real half-potentials relative to a fixed
representative. The curvature equation is needed only on S. The potentials
are smooth on the whole open parameter domain D, in particular when S
is a product of a parameter chart with a closed time interval. -/
theorem extend_polarized_potentials {D S : Set (E × ℝ)} (hd : IsOpen D) (hi : S ⊆ D)
    {H : LineAtlas n Y ι} {η : E → ℝ → Forms n Y} {Ω : Forms n Y}
    (hΩ : Kahler Ω) (hΩ' : InChernClass H Ω)
    (ho : ∀ b t, (b,t) ∈ S → Kahler (η b t))
    (hclass : ∀ b t, (b,t) ∈ S → InChernClass H (η b t))
    (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : (E × ℝ) × Coord n => η q.1.1 q.1.2 c q.2) (D ×ˢ c.dom)) :
    ∃ p : E → ℝ → Y → ℝ, (∀ b t, (b,t) ∈ D → SmoothPotential (n := n) (p b t)) ∧
      (∀ c : Patch n Y, ContDiffOn ℝ ∞
        (fun q : (E × ℝ) × Coord n => p q.1.1 q.1.2 (c.param q.2)) (D ×ˢ c.dom)) ∧
      ∀ b t, (b,t) ∈ S → ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v w,
        η b t c x v w = Ω c x v w + 2 * ddc (p b t) c x v w := by
  classical
  let F : E × ℝ → Forms n Y := fun q => η q.1 q.2
  have A (q : E × ℝ) (hq : q ∈ S) := anchored_difference hΩ hΩ' (ho q.1 q.2 hq)
    (hclass q.1 q.2 hq)
  let p : E × ℝ → C(Y,ℝ) := fun q => if hq : q ∈ S then (A q hq).choose else 0
  have hp (q : E × ℝ) (hq : q ∈ S) :
      SmoothPotential (n := n) (p q) ∧ (∀ y, p q (basepoint y) = 0) ∧
      ∀ (c : Patch n Y) x, x ∈ c.dom → ∀ v w,
        F q c x v w = Ω c x v w + 2 * ddc (p q) c x v w := by
    simp only [p,dite_eq_left hq]
    exact (A q hq).choose_spec
  have hφ := fun q hq => (hp q hq).1
  have he := fun q hq => (hp q hq).2.2
  let L := fun (c : Patch n Y) (q : E × ℝ) (z : Coord n) =>
    ∑ i : Fin n, (F q c z (realFrame n (i,false)) (realFrame n (i,true)) -
      Ω c z (realFrame n (i,false)) (realFrame n (i,true)))
  have hL (c : Patch n Y) : ContDiffOn ℝ ∞ (Function.uncurry (L c)) (D ×ˢ c.dom) := by
    have h0 : ContDiffOn ℝ ∞ (fun q : (E × ℝ) × Coord n => Ω c q.2) (D ×ˢ c.dom) :=
      (hΩ.1 c).1.comp contDiff_snd.contDiffOn (fun _ h => h.2)
    apply ContDiffOn.sum
    intro i _
    exact (((hs c).clm_apply contDiffOn_const).clm_apply contDiffOn_const).sub
      ((h0.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  have eL (q : E × ℝ) (hq : q ∈ S) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
      L c q z = flatLaplace (p q ∘ c.param) z := by
    rw [flatLaplace_eq_trace_ddc (hφ q hq) c hz]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he q hq c z hz,add_sub_cancel_left]
  obtain ⟨f,hf,hf',ef⟩ := glue_extensions (u := p) hd hi hφ (fun q hq => (hp q hq).2.1) L hL eL
  refine ⟨fun b t => f (b,t),fun b t => hf (b,t),hf',?_⟩
  intro b t hbt c x hx v w
  change F (b,t) c x v w = Ω c x v w + 2 * ddc (f (b,t)) c x v w
  rw [ef _ hbt]
  exact he (b,t) hbt c x hx v w

/-- A smooth family of Kähler representatives of the real first Chern
class admits jointly smooth real half-potentials relative to a fixed
representative. No connectedness or initial choice of smooth lifts is needed. -/
theorem smooth_polarized_potentials {D : Set (E × ℝ)} (hd : IsOpen D)
    {H : LineAtlas n Y ι} {η : E → ℝ → Forms n Y} {Ω : Forms n Y}
    (hΩ : Kahler Ω) (hΩ' : InChernClass H Ω)
    (ho : ∀ b t, (b,t) ∈ D → Kahler (η b t))
    (hclass : ∀ b t, (b,t) ∈ D → InChernClass H (η b t))
    (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : (E × ℝ) × Coord n => η q.1.1 q.1.2 c q.2) (D ×ˢ c.dom)) :
    ∃ p : E → ℝ → Y → ℝ, (∀ b t, (b,t) ∈ D → SmoothPotential (n := n) (p b t)) ∧
      (∀ c : Patch n Y, ContDiffOn ℝ ∞
        (fun q : (E × ℝ) × Coord n => p q.1.1 q.1.2 (c.param q.2)) (D ×ˢ c.dom)) ∧
      ∀ b t, (b,t) ∈ D → ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v w,
        η b t c x v w = Ω c x v w + 2 * ddc (p b t) c x v w := by
  exact extend_polarized_potentials hd (Set.Subset.refl D) hΩ hΩ' ho hclass hs

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
