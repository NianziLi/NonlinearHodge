import ComplexFiberBundle.Geometry.Energy.ConjugationCoordinates
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
Li–Sheng, Joint moduli spaces of stable Higgs bundles, Lemma 6.28.
Use pointwise reference frames in the reduction. The reference frames
need no regularity. A genuine smooth atlas of reduction frames gives
all the smoothness tests. Successive local interval transports with
smoothly varying end times give a reduction-preserving identification.
-/

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff Manifold

namespace ComplexFiberBundle.Geometry.Energy.GaugeVariation

set_option maxHeartbeats 2700000

abbrev Plane := ℝ × ℝ

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
  {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
  {K : Subgroup G} {I : Set ℝ} {J : Type*}

abbrev back (x : X) (z : Plane) := (chartAt Plane x).symm z
abbrev origin (x : X) := chartAt Plane x x

theorem back_origin (x : X) : back x (origin x) = x :=
  (chartAt Plane x).left_inv (mem_chart_source Plane x)

theorem origin_mem (x : X) : origin x ∈ (chartAt Plane x).target :=
  (chartAt Plane x).map_source (mem_chart_source Plane x)

def zeroTime (_ : X) (_ : ℝ) : ℝ := 0

def currentTime (_ : X) (t : ℝ) := t

/-- Smoothness in all surface charts and in the real parameter jointly. -/
def GReg (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G]
    (A : X → ℝ → G) (x : X) (t : ℝ) : Prop :=
  ∀ (b : X) (z : Plane), z ∈ (chartAt Plane b).target → back b z = x →
    ContMDiffAt 𝓘(ℝ,Plane × ℝ) 𝓘(ℝ,E) ∞
      (fun p => A (back b p.1) p.2) (z,t)

def TimeReg (s : X → ℝ → ℝ) (x : X) (t : ℝ) : Prop :=
  ∀ (b : X) (z : Plane), z ∈ (chartAt Plane b).target → back b z = x →
    ContDiffAt ℝ ∞ (fun p : Plane × ℝ => s (back b p.1) p.2) (z,t)

theorem zeroTimeReg (x : X) (t : ℝ) : TimeReg zeroTime x t :=
  fun _ _ _ _ => contDiffAt_const

theorem currentTimeReg (x : X) (t : ℝ) : TimeReg currentTime x t :=
  fun _ _ _ _ => (ContinuousLinearMap.snd ℝ Plane ℝ).contDiff.contDiffAt

namespace GReg

variable {A B : X → ℝ → G} {x : X} {t : ℝ}

theorem const (g : G) : GReg E (fun _ : X => fun _ : ℝ => g) x t :=
  fun _ _ _ _ => contMDiffAt_const

theorem congr (h : GReg E A x t)
    (he : ∀ᶠ p in 𝓝 (x,t), B p.1 p.2 = A p.1 p.2) : GReg E B x t := by
  intro b z hz hx
  subst x
  have hc : ContinuousAt (fun p : Plane × ℝ => (back b p.1,p.2)) (z,t) :=
    (((chartAt Plane b).symm.continuousAt hz).comp continuousAt_fst).prodMk continuousAt_snd
  exact (h b z hz rfl).congr_of_eventuallyEq (hc.eventually he)

theorem reparam {s : X → ℝ → ℝ} (h : GReg E A x (s x t)) (hs : TimeReg s x t) :
    GReg E (fun y r => A y (s y r)) x t := by
  intro b z hz hx
  subst x
  have hp : ContDiffAt ℝ ∞ (fun p : Plane × ℝ => (p.1,s (back b p.1) p.2)) (z,t) :=
    (ContinuousLinearMap.fst ℝ Plane ℝ).contDiff.contDiffAt.prodMk (hs b z hz rfl)
  exact (h b z hz rfl).comp (z,t) (contMDiffAt_iff_contDiffAt.mpr hp)

theorem ofTime {f : ℝ → G} (h : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ f t) :
    GReg E (fun _ : X => f) x t := by
  intro b z _ _
  exact h.comp (z,t) (contMDiffAt_iff_contDiffAt.mpr
    (ContinuousLinearMap.snd ℝ Plane ℝ).contDiff.contDiffAt)

theorem timeAt (h : GReg E A x t) : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (A x) t := by
  have hp : ContDiffAt ℝ ∞ (fun s : ℝ => (origin x,s)) t :=
    contDiffAt_const.prodMk contDiffAt_id
  have hh := (h x (origin x) (origin_mem x) (back_origin x)).comp t
    (contMDiffAt_iff_contDiffAt.mpr hp)
  change ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (fun s => A (back x (origin x)) s) t at hh
  rw [back_origin] at hh
  exact hh

variable [IsTopologicalGroup G] [LieGroup 𝓘(ℝ,E) ∞ G]

theorem mul (h : GReg E A x t) (k : GReg E B x t) :
    GReg E (fun y r => A y r * B y r) x t :=
  fun b z hz hx => (h b z hz hx).mul (k b z hz hx)

theorem inv (h : GReg E A x t) : GReg E (fun y r => (A y r)⁻¹) x t :=
  fun b z hz hx => (h b z hz hx).inv

end GReg

/-- In arbitrary pointwise K-frames the fiber is the right G-torsor G
and its reduction is K. Each `frame i` gives the coordinates of a smooth
reduction frame on the open rectangle `base i × times i`. The displayed
transition functions are the changes of those frames. -/
structure ReductionAtlas (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Type*) [TopologicalSpace X] [ChartedSpace Plane X]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (K : Subgroup G) (I : Set ℝ) (J : Type*) where
  base : J → Set X
  times : J → Set ℝ
  openBase : ∀ i, IsOpen (base i)
  openTimes : ∀ i, IsOpen (times i)
  times_sub : ∀ i, times i ⊆ I
  cover : ∀ x : X, ∀ t ∈ I, ∃ i, x ∈ base i ∧ t ∈ times i
  frame : J → X → ℝ → G
  reduced : ∀ i x t, frame i x t ∈ K
  transition : ∀ i j x t, x ∈ base i → t ∈ times i → x ∈ base j → t ∈ times j →
    GReg E (fun y s => (frame j y s)⁻¹ * frame i y s) x t

/-- Left multiplication gives the actual equivariant fiber equivalence. -/
def fiberEquiv (a : G) : G ≃ G where
  toFun := fun g => a * g
  invFun := fun g => a⁻¹ * g
  left_inv := fun _ => by group
  right_inv := fun _ => by group

theorem fiberEquiv_right (a g h : G) : fiberEquiv a (g*h) = fiberEquiv a g * h :=
  (mul_assoc a g h).symm

theorem fiberEquiv_reduced {a : G} (ha : a ∈ K) (g : G) :
    fiberEquiv a g ∈ K ↔ g ∈ K := by
  change a*g ∈ K ↔ g ∈ K
  constructor
  · intro h
    have hm := K.mul_mem (K.inv_mem ha) h
    rwa [inv_mul_cancel_left] at hm
  · exact K.mul_mem ha

/-- Coordinate test for a smooth family of bundle maps between two time
slices, allowing the times to vary with the surface point. -/
def SmoothBetween (P : ReductionAtlas E X K I J) (W : Set ℝ)
    (s r : X → ℝ → ℝ) (A : X → ℝ → G) : Prop :=
  ∀ x t, t ∈ W → ∀ i j, x ∈ P.base i → s x t ∈ P.times i →
    x ∈ P.base j → r x t ∈ P.times j →
    GReg E (fun y v => (P.frame j y (r y v))⁻¹ * A y v * P.frame i y (s y v)) x t

variable [IsTopologicalGroup G] [LieGroup 𝓘(ℝ,E) ∞ G]

namespace SmoothBetween

variable {P : ReductionAtlas E X K I J} {W V : Set ℝ}
  {s r d : X → ℝ → ℝ} {A B : X → ℝ → G}

theorem mono (h : SmoothBetween P W s r A) (hs : V ⊆ W) : SmoothBetween P V s r A :=
  fun x t ht => h x t (hs ht)

theorem inv (h : SmoothBetween P W s r A) :
    SmoothBetween P W r s (fun x t => (A x t)⁻¹) := by
  intro x t ht i j hi hti hj htj
  apply (h x t ht j i hj htj hi hti).inv.congr
  exact Eventually.of_forall fun _ => by group

theorem mul (h : SmoothBetween P W r d A) (k : SmoothBetween P W s r B)
    (hr : ∀ x t, t ∈ W → r x t ∈ I) :
    SmoothBetween P W s d (fun x t => A x t * B x t) := by
  intro x t ht i j hi hti hj htj
  obtain ⟨l,hl,htl⟩ := P.cover x (r x t) (hr x t ht)
  apply ((h x t ht l j hl htl hj htj).mul (k x t ht i l hi hti hl htl)).congr
  exact Eventually.of_forall fun _ => by group

end SmoothBetween

private structure Cutoff (x : X) (U : Set X) where
  weight : X → ℝ
  inner : Set X
  opened : IsOpen inner
  contains : x ∈ inner
  one : ∀ y ∈ inner, weight y = 1
  bounds : ∀ y, 0 ≤ weight y ∧ weight y ≤ 1
  outside : ∀ y ∉ U, ∀ᶠ z in 𝓝 y, weight z = 0
  regular : ∀ y t, TimeReg (fun z _ => weight z) y t

private theorem cutoffExists [T2Space X] [IsManifold 𝓘(ℝ,Plane) ∞ X]
    (x : X) (U : Set X) (ho : IsOpen U) (hx : x ∈ U) : Nonempty (Cutoff x U) := by
  classical
  let c := chartAt Plane x
  have hc : x ∈ c.source := mem_chart_source Plane _
  have ht := c.map_source hc
  have hm : c.symm (c x) ∈ U := by rw [c.left_inv hc]; exact hx
  have hn : c.target ∩ c.symm ⁻¹' U ∈ 𝓝 (c x) := inter_mem
    (c.open_target.mem_nhds ht)
    ((c.symm.continuousAt ht).preimage_mem_nhds (ho.mem_nhds hm))
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let b : ContDiffBump (c x) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let S := c.symm '' closedBall (c x) r
  have hS : IsClosed S :=
    ((isCompact_closedBall (c x) r).image_of_continuousOn
      (c.symm.continuousOn.mono (fun _ hz => (hball hz).1))).isClosed
  have hSU : S ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hball hz).2
  have hSc : S ⊆ c.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact c.map_target (hball hz).1
  let φ (y : X) := if y ∈ c.source then b (c y) else 0
  have hz (y : X) (hy : y ∉ S) : φ y = 0 := by
    by_cases hc' : y ∈ c.source
    · have hdist : r < dist (c y) (c x) := by
        apply lt_of_not_ge
        intro h
        exact hy ⟨c y,Metric.mem_closedBall.mpr h,c.left_inv hc'⟩
      rw [show φ y = b (c y) from if_pos hc']
      exact b.zero_of_le_dist hdist.le
    · exact if_neg hc'
  have hzero (y : X) (hy : y ∉ S) : ∀ᶠ w in 𝓝 y, φ w = 0 := by
    filter_upwards [hS.isOpen_compl.mem_nhds hy] with w hw
    exact hz w hw
  have hsm (y : X) : ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) ∞ φ y := by
    by_cases hy : y ∈ S
    · have hy' := hSc hy
      have hchart : ContMDiffOn 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞
          (extChartAt 𝓘(ℝ,Plane) x) (chartAt Plane x).source := contMDiffOn_extChartAt
      have hcy : ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ c y :=
        (hchart y hy').contMDiffAt (c.open_source.mem_nhds hy')
      have hb : ContDiffAt ℝ ∞ (fun z : Plane => b z) (c y) := b.contDiff.contDiffAt
      apply ((contMDiffAt_iff_contDiffAt.mpr hb).comp y hcy).congr_of_eventuallyEq
      filter_upwards [c.open_source.mem_nhds hy'] with w hw
      exact if_pos hw
    · have hconst : ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) ∞ (fun _ : X => (0 : ℝ)) y :=
        contMDiffAt_const
      exact hconst.congr_of_eventuallyEq (hzero y hy)
  have hone : ∀ᶠ y in 𝓝 x, φ y = 1 := by
    filter_upwards [c.open_source.mem_nhds hc,(c.continuousAt hc).preimage_mem_nhds
      (Metric.ball_mem_nhds (c x) (half_pos hr))] with y hy hdist
    rw [show φ y = b (c y) from if_pos hy]
    exact b.one_of_mem_closedBall (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hdist).le)
  obtain ⟨V,hV,hopen,hxV⟩ := mem_nhds_iff.mp hone
  refine ⟨⟨φ,V,hopen,hxV,fun _ hy => hV hy,?_,?_,?_⟩⟩
  · intro y
    by_cases hy : y ∈ c.source
    · rw [show φ y = b (c y) from if_pos hy]
      exact ⟨by apply b.nonneg,by apply b.le_one⟩
    · rw [show φ y = 0 from if_neg hy]
      exact ⟨le_rfl,zero_le_one⟩
  · intro y hy
    exact hzero y (fun h => hy (hSU h))
  · intro y t a z hz' he
    have h : ContDiffAt ℝ ∞ (fun w => φ (back a w)) z :=
      contMDiffAt_iff_contDiffAt.mp ((hsm (back a z)).comp z (inverseChartSmooth hz'))
    exact h.comp (z,t) (ContinuousLinearMap.fst ℝ Plane ℝ).contDiff.contDiffAt

private structure Motion (P : ReductionAtlas E X K I J) (W : Set ℝ) where
  date : X → ℝ → ℝ
  transport : X → ℝ → G
  regular : ∀ x t, TimeReg date x t
  inside : ∀ x t, t ∈ W → date x t ∈ W
  atZero : ∀ x, date x 0 = 0
  initial : ∀ x, transport x 0 = 1
  reduced : ∀ x t, transport x t ∈ K
  smooth : SmoothBetween P W zeroTime date transport

private def startMotion (P : ReductionAtlas E X K I J) {W : Set ℝ} (hW : 0 ∈ W) :
    Motion P W where
  date := zeroTime
  transport := fun _ _ => 1
  regular := zeroTimeReg
  inside := fun _ _ _ => hW
  atZero := fun _ => rfl
  initial := fun _ => rfl
  reduced := fun _ _ => K.one_mem
  smooth := by
    intro x t ht i j hi hti hj htj
    have h := (P.transition i j x 0 hi hti hj htj).reparam (zeroTimeReg x t)
    apply h.congr
    exact Eventually.of_forall fun _ => by group

private theorem extendMotion {P : ReductionAtlas E X K I J} {W : Set ℝ}
    (hconv : Convex ℝ W) (hWI : W ⊆ I) (m : Motion P W)
    (k : J) (hk : W ⊆ P.times k) {a : X} (b : Cutoff a (P.base k)) :
    ∃ n : Motion P W, (∀ y ∈ b.inner, ∀ t, n.date y t = t) ∧
      ∀ y t, m.date y t = t → n.date y t = t := by
  let τ (x : X) (t : ℝ) := (1-b.weight x) * m.date x t + b.weight x * t
  let A (x : X) (t : ℝ) := P.frame k x (τ x t) * (P.frame k x (m.date x t))⁻¹
  have ht (x : X) (t : ℝ) : TimeReg τ x t := by
    intro d z hz hx
    have hf := b.regular x t d z hz hx
    have h₁ : ContDiffAt ℝ ∞ (fun _ : Plane × ℝ => (1 : ℝ)) (z,t) := contDiffAt_const
    exact ((h₁.sub hf).mul (m.regular x t d z hz hx)).add
      (hf.mul (currentTimeReg x t d z hz hx))
  have hin (x : X) (t : ℝ) (h : t ∈ W) : τ x t ∈ W :=
    hconv (m.inside x t h) h (sub_nonneg.mpr (b.bounds x).2)
      (b.bounds x).1 (sub_add_cancel 1 (b.weight x))
  have hτ₀ (x : X) : τ x 0 = 0 := by simp only [τ,m.atZero,mul_zero,zero_add]
  have he (x : X) (t : ℝ) (h : b.weight x = 0) : τ x t = m.date x t := by
    simp only [τ,h,sub_zero,one_mul,zero_mul,add_zero]
  have ha : SmoothBetween P W m.date τ A := by
    intro x t h i j hi hti hj htj
    by_cases hx : x ∈ P.base k
    · have h₁ := (P.transition k j x (τ x t) hx (hk (hin x t h)) hj htj).reparam (ht x t)
      have h₂ := (P.transition i k x (m.date x t) hi hti hx
        (hk (m.inside x t h))).reparam (m.regular x t)
      apply (h₁.mul h₂).congr
      exact Eventually.of_forall fun _ => by unfold A; group
    · have he₀ := he x t (b.outside x hx).self_of_nhds
      rw [he₀] at htj
      have h₁ := (P.transition i j x (m.date x t) hi hti hj htj).reparam (m.regular x t)
      apply h₁.congr
      have hfst : ContinuousAt (fun p : X × ℝ => p.1) (x,t) := continuousAt_fst
      filter_upwards [hfst.eventually (b.outside x hx)] with p hp
      unfold A
      rw [he p.1 p.2 hp]
      group
  have hmul := ha.mul m.smooth (fun x t h => hWI (m.inside x t h))
  have ha₀ (x : X) : A x 0 * m.transport x 0 = 1 := by
    unfold A
    rw [hτ₀,m.atZero,m.initial,mul_inv_cancel,one_mul]
  have haK (x : X) (t : ℝ) : A x t * m.transport x t ∈ K :=
    K.mul_mem (K.mul_mem (P.reduced _ _ _) (K.inv_mem (P.reduced _ _ _))) (m.reduced x t)
  refine ⟨⟨τ,fun x t => A x t * m.transport x t,ht,hin,hτ₀,ha₀,haK,hmul⟩,?_,?_⟩
  · intro y hy t
    change τ y t = t
    simp only [τ,b.one y hy,sub_self,zero_mul,one_mul,zero_add]
  · intro y t heq
    change τ y t = t
    unfold τ
    rw [heq,← add_mul,sub_add_cancel,one_mul]

/-- The time-direction trivialization of the reduction, constructed by
composing smooth local transports on a finite cover of the central slice. -/
theorem reductionIdentifications [T2Space X] [CompactSpace X]
    [IsManifold 𝓘(ℝ,Plane) ∞ X] (P : ReductionAtlas E X K I J)
    (ho : IsOpen I) (h₀ : 0 ∈ I) :
    ∃ W ∈ 𝓝 (0 : ℝ), W ⊆ I ∧ ∃ F : X → ℝ → G,
      (∀ x, F x 0 = 1) ∧ (∀ x t, F x t ∈ K) ∧
      SmoothBetween P W zeroTime currentTime F := by
  classical
  let i (x : X) := Classical.choose (P.cover x 0 h₀)
  have hi (x : X) : x ∈ P.base (i x) ∧ 0 ∈ P.times (i x) :=
    Classical.choose_spec (P.cover x 0 h₀)
  let b (x : X) := Classical.choice
    (cutoffExists x (P.base (i x)) (P.openBase (i x)) (hi x).1)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => (b x).inner) (fun x => (b x).opened)
    (fun x _ => mem_iUnion.mpr ⟨x,(b x).contains⟩)
  have hv : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x : ↥s, t ∈ P.times (i x.val) := by
    rw [eventually_all]
    intro x
    exact (P.openTimes _).mem_nhds (hi x.val).2
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    ((show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ I from ho.mem_nhds h₀).and hv)
  let W := ball (0 : ℝ) r
  have hW : W ⊆ I := fun _ ht => (hball ht).1
  have hdate : ∀ a : Finset X, a ⊆ s → ∃ m : Motion P W,
      ∀ x ∈ a, ∀ y ∈ (b x).inner, ∀ t, m.date y t = t := by
    intro a
    induction a using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨startMotion P (Metric.mem_ball_self hr),fun x hx => (Finset.notMem_empty x hx).elim⟩
    | insert x a hn ih =>
      intro ha
      have hxs := ha (Finset.mem_insert_self x a)
      have has : a ⊆ s := fun y hy => ha (Finset.mem_insert_of_mem hy)
      obtain ⟨m,hm⟩ := ih has
      have htk : W ⊆ P.times (i x) := fun _ ht => (hball ht).2 ⟨x,hxs⟩
      obtain ⟨n,hnew,hkeep⟩ := extendMotion (convex_ball 0 r) hW m (i x) htk (b x)
      refine ⟨n,?_⟩
      intro z hz y hy t
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hnew y hy t
      · exact hkeep y t (hm z hz' y hy t)
  obtain ⟨m,hm⟩ := hdate s (fun _ h => h)
  have he : m.date = currentTime := by
    funext y t
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hs (mem_univ y))
    obtain ⟨hx',hy⟩ := mem_iUnion.mp hx
    exact hm x hx' y hy t
  have hsm := m.smooth
  rw [he] at hsm
  exact ⟨W,Metric.ball_mem_nhds _ hr,hW,m.transport,m.initial,m.reduced,hsm⟩

end ComplexFiberBundle.Geometry.Energy.GaugeVariation
end
