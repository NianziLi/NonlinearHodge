import NonlinearBKNMorphism.Algebra.LieTheory.RealLieCoordinates
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
Li–Sheng, Associated bundles, Definition 2.34. Continuation of a local
group homomorphism over a simply connected group. The successive local
products record the lift to the integral leaf. The quadrilateral identity
proves invariance of its endpoint under homotopies fixing the endpoints.
-/

open Filter Set Topology ChartedSpace
open scoped Manifold ContDiff

namespace ComplexFiberBundle.Algebra.LieGroups.RealIntegration

noncomputable section

set_option maxHeartbeats 2700000

private theorem propagate {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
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

private theorem segmentNear {t : unitInterval} {s : Set unitInterval} (hs : s ∈ 𝓝 t) :
    ∀ᶠ r in 𝓝 t, ∀ i : unitInterval, (t ≤ i ∧ i ≤ r) ∨ (r ≤ i ∧ i ≤ t) → i ∈ s := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [Metric.ball_mem_nhds t hε] with r hr
  intro i hi
  apply hsub
  change dist (i : ℝ) (t : ℝ) < ε
  change dist (r : ℝ) (t : ℝ) < ε at hr
  rw [Real.dist_eq,abs_lt] at hr ⊢
  rcases hr with ⟨hl,hu⟩
  rcases hi with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · change (t : ℝ) ≤ (i : ℝ) at h1
    change (i : ℝ) ≤ (r : ℝ) at h2
    constructor <;> linarith
  · change (r : ℝ) ≤ (i : ℝ) at h1
    change (i : ℝ) ≤ (t : ℝ) at h2
    constructor <;> linarith

private theorem tube {s : unitInterval} {P : unitInterval × unitInterval → Prop}
    (h : ∀ t, ∀ᶠ z in 𝓝 (s,t), P z) : ∀ᶠ r in 𝓝 s, ∀ t, P (r,t) := by
  classical
  have ex (t : unitInterval) : ∃ u v : Set unitInterval,
      u ∈ 𝓝 s ∧ IsOpen v ∧ t ∈ v ∧ ∀ r ∈ u, ∀ w ∈ v, P (r,w) := by
    obtain ⟨u,hu,v,hv,huv⟩ := mem_nhds_prod_iff.mp (h t)
    obtain ⟨v',hsub,ho,ht⟩ := mem_nhds_iff.mp hv
    exact ⟨u,v',hu,ho,ht,fun r hr w hw =>
      huv (show (r,w) ∈ u ×ˢ v from ⟨hr,hsub hw⟩)⟩
  choose U V hU oV mV hp using ex
  have cover : (univ : Set unitInterval) ⊆ ⋃ i, V i :=
    fun i _ => mem_iUnion.mpr ⟨i,mV i⟩
  obtain ⟨w,hw⟩ := isCompact_univ.elim_finite_subcover V oV cover
  have ev (d : Finset unitInterval) : ∀ᶠ r in 𝓝 s, ∀ i ∈ d, r ∈ U i := by
    induction d using Finset.induction_on with
    | empty => exact Eventually.of_forall (by simp)
    | @insert i d _ ih =>
      filter_upwards [hU i,ih] with r hr hd
      intro j hj
      rcases Finset.mem_insert.mp hj with e | e
      · subst j
        exact hr
      · exact hd j e
  filter_upwards [ev w] with r hr
  intro t
  obtain ⟨i,hi,hit⟩ := mem_iUnion₂.mp (hw (mem_univ t))
  exact hp i r (hr i hi) t hit

variable {G K : Type*} [Group G] [Group K]

private def Law (V : Set G) (b : G → K) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, b (x * y) = b x * b y

private def step (b : G → K) (x y : G) : K := b (x⁻¹ * y)

private def Follows (b : G → K) (c : unitInterval → G) (a : unitInterval → K) : Prop :=
  ∀ t, ∀ᶠ u in 𝓝 t, a u = a t * step b (c t) (c u)

private def Ends (b : G → K) (c : unitInterval → G) (z : K) : Prop :=
  ∃ a : unitInterval → K, a 0 = 1 ∧ Follows b c a ∧ a 1 = z

variable {V : Set G} {b : G → K}

private theorem joinStep (hm : Law V b) {x y z : G}
    (h1 : x⁻¹ * y ∈ V) (h2 : y⁻¹ * z ∈ V) :
    step b x y * step b y z = step b x z := by
  unfold step
  rw [← hm _ h1 _ h2,mul_assoc,mul_inv_cancel_left]

private theorem endsUnique {c : unitInterval → G} {v w : K}
    (hv : Ends b c v) (hw : Ends b c w) : v = w := by
  obtain ⟨a,ha,ha',ea⟩ := hv
  obtain ⟨d,hd,hd',ed⟩ := hw
  have eq : ∀ t, a t = d t := by
    refine propagate (fun t => a t = d t) 0 (ha.trans hd.symm) ?_
    intro t
    filter_upwards [ha' t,hd' t] with u hu hu'
    rw [hu,hu']
    exact ⟨fun e => mul_right_cancel e,fun e => by rw [e]⟩
  exact ea.symm.trans ((eq 1).trans ed)

variable [TopologicalSpace G] [IsTopologicalGroup G]

private theorem increment {c : unitInterval → G} {t : unitInterval}
    (h : ContinuousAt c t) : Tendsto (fun u => (c t)⁻¹ * c u) (𝓝 t) (𝓝 (1 : G)) :=
  atLimit (continuousAt_const.mul h) (inv_mul_cancel _)

private theorem primitive (ho : IsOpen V) (h1 : (1 : G) ∈ V) (hb : b 1 = 1)
    (hm : Law V b) (c : unitInterval → G) (hc : Continuous c) :
    ∃ a : unitInterval → K, a 0 = 1 ∧ Follows b c a := by
  classical
  let P (r : unitInterval) := ∃ a : unitInterval → K, a 0 = 1 ∧
    ∀ t ≤ r, ∀ᶠ u in 𝓝 t, u ≤ r → a u = a t * step b (c t) (c u)
  have base : P 0 := by
    refine ⟨fun _ => 1,rfl,?_⟩
    intro t ht
    have et : t = 0 := le_antisymm ht t.property.1
    subst t
    exact Eventually.of_forall fun u hu => by
      have eu : u = 0 := le_antisymm hu u.property.1
      subst u
      simp [step,hb]
  have down {r s : unitInterval} (hrs : r ≤ s) : P s → P r := by
    rintro ⟨a,ha,hl⟩
    exact ⟨a,ha,fun t ht => (hl t (ht.trans hrs)).mono
      fun u hu h => hu (h.trans hrs)⟩
  have up {r s : unitInterval} (hrs : r ≤ s)
      (hsmall : ∀ i, r ≤ i → i ≤ s → ∀ j, r ≤ j → j ≤ s → (c i)⁻¹ * c j ∈ V) :
      P r → P s := by
    rintro ⟨a,ha,hl⟩
    let d (t : unitInterval) := if t ≤ r then a t else a r * step b (c r) (c t)
    have dl (t : unitInterval) (ht : t ≤ r) : d t = a t := if_pos ht
    have dr (t : unitInterval) (ht : r < t) :
        d t = a r * step b (c r) (c t) := if_neg (not_le.mpr ht)
    refine ⟨d,(dl 0 r.property.1).trans ha,?_⟩
    intro t ht
    rcases lt_trichotomy t r with lt | eq | gt
    · filter_upwards [hl t lt.le,Iio_mem_nhds lt] with u hu hur
      intro _
      have hur' : u < r := hur
      rw [dl u hur'.le,dl t lt.le]
      exact hu hur'.le
    · subst t
      filter_upwards [hl r le_rfl] with u hu
      intro _
      rw [dl r le_rfl]
      by_cases h : u ≤ r
      · rw [dl u h]
        exact hu h
      · exact if_neg h
    · filter_upwards [Ioi_mem_nhds gt] with u hu
      intro hus
      have hru : r < u := hu
      rw [dr t gt,dr u hru,mul_assoc,
        joinStep hm (hsmall r le_rfl hrs t gt.le ht) (hsmall t gt.le ht u hru.le hus)]
  have all : ∀ t, P t := by
    refine propagate P 0 base ?_
    intro t
    have lim : Tendsto (fun z : unitInterval × unitInterval => (c z.1)⁻¹ * c z.2)
        (𝓝 (t,t)) (𝓝 (1 : G)) :=
      atLimit (((hc.comp continuous_fst).inv.mul (hc.comp continuous_snd)).continuousAt)
        (inv_mul_cancel _)
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (lim (ho.mem_nhds h1))
    filter_upwards [segmentNear (inter_mem hA hB)] with r hr
    rcases le_total t r with htr | hrt
    · refine ⟨down htr,up htr ?_⟩
      intro i hti hir j htj hjr
      exact hAB (show (i,j) ∈ A ×ˢ B from
        ⟨(hr i (Or.inl ⟨hti,hir⟩)).1,(hr j (Or.inl ⟨htj,hjr⟩)).2⟩)
    · refine ⟨up hrt ?_,down hrt⟩
      intro i hri hit j hrj hjt
      exact hAB (show (i,j) ∈ A ×ˢ B from
        ⟨(hr i (Or.inr ⟨hri,hit⟩)).1,(hr j (Or.inr ⟨hrj,hjt⟩)).2⟩)
  obtain ⟨a,ha,hl⟩ := all 1
  exact ⟨a,ha,fun t => (hl t t.property.2).mono fun u hu => hu u.property.2⟩

private theorem carry (ho : IsOpen V) (h1 : (1 : G) ∈ V) (hm : Law V b)
    {c d : unitInterval → G} (hc : Continuous c) (hd : Continuous d)
    (hclose : ∀ t, (c t)⁻¹ * d t ∈ V) {a : unitInterval → K}
    (ha : Follows b c a) :
    Follows b d (fun t => a t * step b (c t) (d t)) := by
  intro t
  have dc : Tendsto (fun u => (c t)⁻¹ * c u) (𝓝 t) (𝓝 (1 : G)) :=
    increment hc.continuousAt
  have dd : Tendsto (fun u => (d t)⁻¹ * d u) (𝓝 t) (𝓝 (1 : G)) :=
    increment hd.continuousAt
  filter_upwards [ha t,dc (ho.mem_nhds h1),dd (ho.mem_nhds h1)] with u hu hcu hdu
  rw [hu,mul_assoc,mul_assoc,joinStep hm hcu (hclose u),joinStep hm (hclose t) hdu]

private theorem carryEnd (ho : IsOpen V) (h1 : (1 : G) ∈ V) (hb : b 1 = 1)
    (hm : Law V b) {c d : unitInterval → G} (hc : Continuous c) (hd : Continuous d)
    (hclose : ∀ t, (c t)⁻¹ * d t ∈ V) (e0 : c 0 = d 0) (e1 : c 1 = d 1)
    {z : K} (hz : Ends b c z) : Ends b d z := by
  obtain ⟨a,ha,hl,ea⟩ := hz
  refine ⟨fun t => a t * step b (c t) (d t),?_,carry ho h1 hm hc hd hclose hl,?_⟩
  · simp only [step,e0,inv_mul_cancel,hb,ha,one_mul]
  · simp only [step,e1,inv_mul_cancel,hb,ea,mul_one]

private theorem homotopyEnd [SimplyConnectedSpace G]
    (ho : IsOpen V) (h1 : (1 : G) ∈ V) (hb : b 1 = 1) (hm : Law V b)
    {x : G} (c d : Path (1 : G) x) {z : K} (hz : Ends b c z) : Ends b d z := by
  have hcd : c.Homotopic d := by
    first
    | exact SimplyConnectedSpace.paths_homotopic c d
    | exact (simply_connected_iff_paths_homotopic.mp
        (inferInstance : SimplyConnectedSpace G)).2 c d
  obtain ⟨w⟩ := hcd
  let row := fun r t : unitInterval => w (r,t)
  have hw : Continuous (fun q : unitInterval × unitInterval => w q) := map_continuous w
  have rc (r : unitInterval) : Continuous (row r) :=
    hw.comp (continuous_const.prodMk continuous_id)
  have w0 (r : unitInterval) : row r 0 = 1 := by simp [row]
  have w1 (r : unitInterval) : row r 1 = x := by simp [row]
  have close (s : unitInterval) : ∀ᶠ r in 𝓝 s, ∀ t,
      (row s t)⁻¹ * row r t ∈ V ∧ (row r t)⁻¹ * row s t ∈ V := by
    refine tube (s := s) (P := fun z =>
      (row s z.2)⁻¹ * row z.1 z.2 ∈ V ∧
      (row z.1 z.2)⁻¹ * row s z.2 ∈ V) ?_
    intro t
    have l : Continuous (fun p : unitInterval × unitInterval => w (s,p.2)) :=
      hw.comp (continuous_const.prodMk continuous_snd)
    have t1 : Tendsto (fun p : unitInterval × unitInterval => (w (s,p.2))⁻¹ * w p)
        (𝓝 (s,t)) (𝓝 (1 : G)) :=
      atLimit (l.inv.mul hw).continuousAt (inv_mul_cancel _)
    have t2 : Tendsto (fun p : unitInterval × unitInterval => (w p)⁻¹ * w (s,p.2))
        (𝓝 (s,t)) (𝓝 (1 : G)) :=
      atLimit (hw.inv.mul l).continuousAt (inv_mul_cancel _)
    filter_upwards [t1 (ho.mem_nhds h1),t2 (ho.mem_nhds h1)] with p hp hp'
    exact ⟨hp,hp'⟩
  have start : Ends b (row 0) z := by
    have e : row 0 = (c : unitInterval → G) := by
      funext t
      simp [row]
    rw [e]
    exact hz
  have all : ∀ r, Ends b (row r) z := by
    refine propagate (fun r => Ends b (row r) z) 0 start ?_
    intro s
    filter_upwards [close s] with r hr
    constructor
    · exact carryEnd ho h1 hb hm (rc r) (rc s) (fun t => (hr t).2)
        ((w0 r).trans (w0 s).symm) ((w1 r).trans (w1 s).symm)
    · exact carryEnd ho h1 hb hm (rc s) (rc r) (fun t => (hr t).1)
        ((w0 s).trans (w0 r).symm) ((w1 s).trans (w1 r).symm)
  have e : row 1 = (d : unitInterval → G) := by
    funext t
    simp [row]
  rw [← e]
  exact all 1

private theorem smallPaths (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E G] (ho : IsOpen V) (h1 : (1 : G) ∈ V) :
    ∀ᶠ y in 𝓝 (1 : G), ∃ c : unitInterval → G,
      Continuous c ∧ c 0 = 1 ∧ c 1 = y ∧ ∀ t, c t ∈ V := by
  let e := chartAt E (1 : G)
  have he : (1 : G) ∈ e.source := mem_chart_source E _
  have te : Tendsto e (𝓝 (1 : G)) (𝓝 (e 1)) := e.continuousAt he
  have td : Tendsto e.symm (𝓝 (e 1)) (𝓝 (1 : G)) :=
    atLimit (e.symm.continuousAt (e.map_source he)) (e.left_inv he)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds (e.map_source he)) (td (ho.mem_nhds h1)))
  filter_upwards [e.open_source.mem_nhds he,te (Metric.ball_mem_nhds (e 1) hr)]
    with y hy hy'
  let l (t : unitInterval) := (t : ℝ) • (e y - e 1) + e 1
  have ct : Continuous (fun t : unitInterval => (t : ℝ)) := continuous_subtype_val
  have cc : Continuous (fun _ : unitInterval => e y - e 1) := continuous_const
  have cl : Continuous l := (ct.smul cc).add continuous_const
  have hl (t : unitInterval) : l t ∈ e.target ∩ e.symm ⁻¹' V := by
    apply hsub
    change dist (l t) (e 1) < r
    rw [dist_eq_norm,show l t - e 1 = (t : ℝ) • (e y - e 1) by
      simp only [l,add_sub_cancel_right],norm_smul,Real.norm_eq_abs,
      abs_of_nonneg t.property.1]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.property.2)
    rw [← dist_eq_norm]
    exact hy'
  have l0 : l 0 = e 1 := by
    change (0 : ℝ) • (e y - e 1) + e 1 = e 1
    rw [zero_smul,zero_add]
  have l1 : l 1 = e y := by
    change (1 : ℝ) • (e y - e 1) + e 1 = e y
    rw [one_smul,sub_add_cancel]
  refine ⟨fun t => e.symm (l t),?_,?_,?_,fun t => (hl t).2⟩
  · exact continuous_iff_continuousAt.mpr fun t =>
      (e.symm.continuousAt (hl t).1).comp cl.continuousAt
  · exact (congrArg e.symm l0).trans (e.left_inv he)
  · exact (congrArg e.symm l1).trans (e.left_inv hy)

/-- The endpoint of the lift is independent of the chosen path.
Small paths give the group law first for increments near one, then
connectedness propagates it to arbitrary increments. -/
theorem extendLocal (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E G] [ConnectedSpace G] [SimplyConnectedSpace G]
    (b : G → K) (hb : b 1 = 1)
    (hlaw : ∀ᶠ q in 𝓝 ((1 : G),(1 : G)), b (q.1 * q.2) = b q.1 * b q.2) :
    ∃ f : G →* K, (f : G → K) =ᶠ[𝓝 (1 : G)] b := by
  classical
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp hlaw
  obtain ⟨V,hsub,ho,h1⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have hm : Law V b := fun x hx y hy =>
    hst (show (x,y) ∈ s ×ˢ t from ⟨(hsub hx).1,(hsub hy).2⟩)
  have ex (x : G) : ∃ z : K, ∀ c : Path (1 : G) x, Ends b c z := by
    obtain ⟨c⟩ : Nonempty (Path (1 : G) x) := PathConnectedSpace.joined _ _
    obtain ⟨a,ha,hf⟩ := primitive ho h1 hb hm c c.continuous
    exact ⟨a 1,fun d => homotopyEnd ho h1 hb hm c d ⟨a,ha,hf,rfl⟩⟩
  choose f hf using ex
  have f1 : f 1 = 1 := by
    have h : Ends b (Path.refl (1 : G)) 1 := by
      refine ⟨fun _ => 1,rfl,?_,rfl⟩
      intro t
      exact Eventually.of_forall fun u => by simp [step,hb]
    exact endsUnique (hf 1 (Path.refl 1)) h
  have near : ∀ᶠ y in 𝓝 (1 : G), ∀ x, f (x * y) = f x * b y := by
    filter_upwards [smallPaths E ho h1] with y hy
    obtain ⟨l,cl,l0,l1,hl⟩ := hy
    intro x
    obtain ⟨c⟩ : Nonempty (Path (1 : G) x) := PathConnectedSpace.joined _ _
    let d : Path (1 : G) (x * y) :=
      ⟨⟨fun t => c t * l t,c.continuous.mul cl⟩,
        by change c 0 * l 0 = 1; rw [c.source,l0,one_mul],
        by change c 1 * l 1 = x * y; rw [c.target,l1]⟩
    have close (t : unitInterval) : (c t)⁻¹ * d t ∈ V := by
      change (c t)⁻¹ * (c t * l t) ∈ V
      rw [inv_mul_cancel_left]
      exact hl t
    obtain ⟨a,ha,hf',ea⟩ := hf x c
    have he : Ends b d (f x * b y) := by
      refine ⟨fun t => a t * step b (c t) (d t),?_,
        carry ho h1 hm c.continuous d.continuous close hf',?_⟩
      · simp only [step,c.source,d.source,inv_mul_cancel,hb,ha,one_mul]
      · simp only [step,c.target,d.target,inv_mul_cancel_left,ea]
    exact endsUnique (hf (x*y) d) he
  have mul (x y : G) : f (x * y) = f x * f y := by
    refine propagate (fun u => f (x * u) = f x * f u) (1 : G)
      (by simp only [mul_one,f1]) ?_ y
    intro u
    have lim : Tendsto (fun v => u⁻¹ * v) (𝓝 u) (𝓝 (1 : G)) :=
      atLimit (continuousAt_const.mul continuousAt_id) (inv_mul_cancel _)
    filter_upwards [lim.eventually near] with v hv
    have a := hv (x * u)
    have d := hv u
    rw [mul_assoc,mul_inv_cancel_left] at a
    rw [mul_inv_cancel_left] at d
    rw [a,d,← mul_assoc]
    exact ⟨fun e => mul_right_cancel e,fun e => by rw [e]⟩
  let Φ : G →* K := { toFun := f, map_one' := f1, map_mul' := mul }
  refine ⟨Φ,?_⟩
  filter_upwards [near] with y hy
  change f y = b y
  simpa only [one_mul,f1] using hy 1

end

end ComplexFiberBundle.Algebra.LieGroups.RealIntegration
