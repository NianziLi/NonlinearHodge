import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.CompactOpen
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import NonlinearBKNMorphism.Geometry.Mabuchi.ClosedAutomorphismSubgroupInDiff

/-!
Li–Sheng, arXiv 2602.13838v3, proof of Lemma 5.26, line 2205,
citing [corro21, Theorem 2.23].

We prove the compact-open containment step on the compact finite-dimensional
fiber of Section 5. Local comparisons on unit spheres give uniform bounds
for coordinate differentials. The compactness argument is the pointwise
closure proof of Arzelà–Ascoli, applied in both directions.
-/

noncomputable section

open Set Filter Metric Topology
open scoped Topology Manifold ContDiff

namespace NzLean.NonlinearHarmonicMetrics.CompactOpenMetricPairControl

set_option maxHeartbeats 2700000

universe u v

/-- A smooth real Riemannian metric, given in the covering atlas of
preferred charts. The overlap equation is the tensor transformation law.
Zero extension fixes the irrelevant values outside each chart target. -/
structure SmoothMetric (E : Type u) (X : Type v) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] where
  form : X → E → E →L[ℝ] E →L[ℝ] ℝ
  outside : ∀ (p : X) (z : E), z ∉ (chartAt E p).target → form p z = 0
  smooth : ∀ (p : X) (z : E), z ∈ (chartAt E p).target →
    ∀ a b : E, ContDiffAt ℝ ∞
      (fun t : E × E × E => form p t.1 t.2.1 t.2.2) (z,a,b)
  symmetric : ∀ (p : X) (z : E), z ∈ (chartAt E p).target →
    ∀ a b : E, form p z a b = form p z b a
  positive : ∀ (p : X) (z : E), z ∈ (chartAt E p).target →
    ∀ a : E, a ≠ 0 → 0 < form p z a a
  overlap : ∀ p q x : X, x ∈ (chartAt E p).source →
    x ∈ (chartAt E q).source →
    let D := fderiv ℝ (fun t : E => chartAt E q ((chartAt E p).symm t))
      (chartAt E p x)
    ∀ a b : E, form p (chartAt E p x) a b =
      form q (chartAt E q x) (D a) (D b)

variable {E : Type u} {X : Type v} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]

def testValue (g : SmoothMetric E X) (p : X) (t : E × E × E) : ℝ :=
  g.form p t.1 t.2.1 t.2.2

/-- The smooth compact-open topology in tensor coordinates. The tests
range over compact subsets of the coordinate domain with two tangent
vectors, and over derivatives of every order of the evaluation function. -/
def smoothSubbasis : Set (Set (SmoothMetric E X)) :=
  {A | ∃ (p : X) (L : Set (E × E × E)), IsCompact L ∧
    (∀ t ∈ L, t.1 ∈ (chartAt E p).target) ∧
    ((∃ V : Set ℝ, IsOpen V ∧ A = {g | MapsTo (testValue g p) L V}) ∨
      ∃ (n : ℕ) (V : Set (ContinuousMultilinearMap ℝ
          (fun _ : Fin n => E × E × E) ℝ)),
        IsOpen V ∧ A = {g | MapsTo (iteratedFDeriv ℝ n (testValue g p)) L V})}

instance smoothMetricTopology : TopologicalSpace (SmoothMetric E X) :=
  TopologicalSpace.generateFrom smoothSubbasis

private lemma evalCont [ProperSpace E] (g : SmoothMetric E X) (p : X)
    (z a b : E) (hz : z ∈ (chartAt E p).target) :
    ContinuousAt (fun t : SmoothMetric E X × E × E × E =>
      testValue t.1 p t.2) (g,z,a,b) := by
  intro S hS
  change S ∈ 𝓝 (testValue g p (z,a,b)) at hS
  have hv : interior S ∈ 𝓝 (testValue g p (z,a,b)) :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hS)
  have he : testValue g p ⁻¹' interior S ∈ 𝓝 (z,a,b) :=
    (g.smooth p z hz a b).continuousAt.tendsto hv
  have ht : {t : E × E × E | t.1 ∈ (chartAt E p).target} ∈ 𝓝 (z,a,b) :=
    (continuous_fst.tendsto (z,a,b)) ((chartAt E p).open_target.mem_nhds hz)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem ht he)
  let L := closedBall (z,a,b) (r / 2)
  have hL : L ⊆ ball (z,a,b) r := closedBall_subset_ball (half_lt_self hr)
  have hLn : L ∈ 𝓝 (z,a,b) := Metric.closedBall_mem_nhds _ (half_pos hr)
  let A : Set (SmoothMetric E X) := {k | MapsTo (testValue k p) L (interior S)}
  have hbasic : A ∈ smoothSubbasis (E := E) (X := X) := by
    refine ⟨p,L,isCompact_closedBall _ _,?_,Or.inl ⟨interior S,isOpen_interior,rfl⟩⟩
    intro t h
    exact (hsub (hL h)).1
  have hA : IsOpen A := TopologicalSpace.GenerateOpen.basic _ hbasic
  have hg : g ∈ A := by
    intro t h
    exact (hsub (hL h)).2
  change (fun t : SmoothMetric E X × E × E × E => testValue t.1 p t.2) ⁻¹' S ∈
    𝓝 (g,z,a,b)
  rw [nhds_prod_eq]
  refine mem_prod_iff.mpr ⟨A,hA.mem_nhds hg,L,hLn,?_⟩
  intro t h
  have hval : testValue t.1 p t.2 ∈ interior S := h.1 h.2
  change testValue t.1 p t.2 ∈ S
  exact interior_subset hval

/-- The coordinate expression of a map in a source and a target chart. -/
def chartExpression (p q : X) (f : X → X) (z : E) : E :=
  chartAt E q (f ((chartAt E p).symm z))

/-- The equation k = f* h, tested on arbitrary pairs of real tangent
vectors at every point where the two coordinate expressions are defined. -/
def PullsBack (h k : SmoothMetric E X) (f : X → X) : Prop :=
  ∀ (p q : X) (z : E), z ∈ (chartAt E p).target →
    f ((chartAt E p).symm z) ∈ (chartAt E q).source →
    let F := chartExpression (E := E) p q f
    let D := fderiv ℝ F z
    ∀ a b : E, h.form q (F z) (D a) (D b) = k.form p z a b

/-- Positivity makes the coordinate differential injective. Finite
dimensionality then supplies its continuous linear inverse. -/
private lemma differential [FiniteDimensional ℝ E]
    {h k : SmoothMetric E X} {f : X → X} (hp : PullsBack h k f)
    (p q : X) (z : E) (hz : z ∈ (chartAt E p).target)
    (hq : f ((chartAt E p).symm z) ∈ (chartAt E q).source) :
    ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (chartExpression (E := E) p q f) (L : E →L[ℝ] E) z ∧
      ∀ a b : E, h.form q (chartExpression p q f z) (L a) (L b) =
        k.form p z a b := by
  classical
  let F : E → E := chartExpression p q f
  let D := fderiv ℝ F z
  have he : ∀ a b : E, h.form q (F z) (D a) (D b) = k.form p z a b :=
    hp p q z hz hq
  have hker (a : E) (ha : D a = 0) : a = 0 := by
    by_contra hn
    have e := he a a
    rw [ha] at e
    have hzero : k.form p z a a = 0 := by
      rw [← e]
      simp
    exact (k.positive p z hz a hn).ne' hzero
  have hd : DifferentiableAt ℝ F z := by
    by_contra hn
    have hzero : D = 0 := fderiv_zero_of_not_differentiableAt hn
    have hF : F = fun _ : E => (0 : E) := by
      funext t
      apply hker
      simp [hzero]
    apply hn
    rw [hF]
    fun_prop
  have hi : Function.Injective D.toLinearMap := by
    intro a b hab
    change D a = D b at hab
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub,hab,sub_self]
  have hs : Function.Surjective D.toLinearMap := by
    rw [← LinearMap.injective_iff_surjective]
    exact hi
  let L : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective D.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  have hLD : (L : E →L[ℝ] E) = D := ContinuousLinearMap.ext fun _ => rfl
  refine ⟨L,?_,?_⟩
  · rw [hLD]
    exact hd.hasFDerivAt
  · exact he

/-- Inverting the local differential reverses the tensor equation. -/
private lemma inversePullback [FiniteDimensional ℝ E]
    {h k : SmoothMetric E X} {f g : X → X}
    (cg : Continuous g) (hr : ∀ x, f (g x) = x) (hp : PullsBack h k f) :
    PullsBack k h g := by
  intro p q z hz hq
  let a := chartAt E p
  let b := chartAt E q
  let G : E → E := chartExpression p q g
  let F : E → E := chartExpression q p f
  have c : ContinuousAt (fun t : E => g (a.symm t)) z :=
    (cg.tendsto (a.symm z)).comp
      (a.continuousOn_symm.continuousAt (a.open_target.mem_nhds hz)).tendsto
  have cG : ContinuousAt G z :=
    (b.continuousOn.continuousAt (b.open_source.mem_nhds hq)).tendsto.comp c.tendsto
  have hcomp : ∀ᶠ t in 𝓝 z, F (G t) = t := by
    have hmem : ∀ᶠ t in 𝓝 z, g (a.symm t) ∈ b.source :=
      c.tendsto (b.open_source.mem_nhds hq)
    filter_upwards [a.open_target.mem_nhds hz,hmem] with t ht htq
    change a (f (b.symm (b (g (a.symm t))))) = t
    rw [b.left_inv htq,hr (a.symm t),a.right_inv ht]
  have hq' : f (b.symm (G z)) ∈ a.source := by
    change f (b.symm (b (g (a.symm z)))) ∈ a.source
    rw [b.left_inv hq,hr (a.symm z)]
    exact a.map_target hz
  obtain ⟨L,hL,he⟩ := differential hp q p (G z) (b.map_source hq) hq'
  have hL' : HasFDerivAt F (L : E →L[ℝ] E) (G z) := hL
  have hi : HasFDerivAt G (L.symm : E →L[ℝ] E) z :=
    HasFDerivAt.of_local_left_inverse cG hL' hcomp
  change ∀ u v : E, k.form q (G z) (fderiv ℝ G z u) (fderiv ℝ G z v) =
    h.form p z u v
  intro u v
  rw [hi.fderiv]
  have e := he (L.symm u) (L.symm v)
  change h.form p (F (G z)) (L (L.symm u)) (L (L.symm v)) =
    k.form q (G z) (L.symm u) (L.symm v) at e
  have hfix : F (G z) = z := hcomp.self_of_nhds
  rw [hfix] at e
  simp only [L.apply_symm_apply] at e
  exact e.symm

/-- A compact parameter set turns joint neighborhoods into a single
neighborhood for the remaining variable. -/
private lemma onCompact {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {a : P} {s : Set Q} (hs : IsCompact s) {R : P → Q → Prop}
    (h : ∀ b ∈ s, ∀ᶠ t in 𝓝 (a,b), R t.1 t.2) :
    ∀ᶠ x in 𝓝 a, ∀ b ∈ s, R x b := by
  classical
  have aux (b : ↥s) : ∃ (U : Set P) (V : Set Q),
      U ∈ 𝓝 a ∧ IsOpen V ∧ b.val ∈ V ∧ ∀ x ∈ U, ∀ y ∈ V, R x y := by
    have hb := h b.val b.property
    rw [nhds_prod_eq] at hb
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp hb
    refine ⟨U,interior V,hU,isOpen_interior,mem_interior_iff_mem_nhds.mpr hV,?_⟩
    intro x hx y hy
    exact hUV (show (x,y) ∈ U ×ˢ V from ⟨hx,interior_subset hy⟩)
  choose U V hU hV hcenter hUV using aux
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover V hV (by
    intro b hb
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,hcenter ⟨b,hb⟩⟩)
  have hfin (l : Finset (↥s)) : ∀ᶠ x in 𝓝 a, ∀ i ∈ l, x ∈ U i := by
    induction l using Finset.induction_on with
    | empty => simp
    | @insert i l hi ih =>
      have hui : ∀ᶠ x in 𝓝 a, x ∈ U i := hU i
      filter_upwards [hui,ih] with x hx hxl
      intro j hj
      rcases Finset.mem_insert.mp hj with he | he
      · rw [he]
        exact hx
      · exact hxl j he
  filter_upwards [hfin t] with x hx
  intro b hb
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hb)
  obtain ⟨hit,hib⟩ := mem_iUnion.mp hi
  exact hUV i x (hx i hit) b hib

private def smaller (p q : X) (t : E × E × E)
    (a : (SmoothMetric E X × SmoothMetric E X) × E) : Prop :=
  a.1.2.form p t.1 t.2.2 t.2.2 < a.1.1.form q t.2.1 a.2 a.2

private lemma nearZero [ProperSpace E] (p q : X) {z w : E}
    (hz : z ∈ (chartAt E p).target) (hw : w ∈ (chartAt E q).target)
    (m : SmoothMetric E X × SmoothMetric E X) (v : E)
    (hv : v ∈ sphere (0 : E) 1) :
    ∀ᶠ t in 𝓝 ((z,w,(0 : E)),(m,v)), smaller p q t.1 t.2 := by
  have hn : v ≠ 0 := by
    have hv' : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv
    intro he
    rw [he,norm_zero] at hv'
    exact zero_ne_one hv'
  let a := ((z,w,(0 : E)),(m,v))
  let L : (E × E × E) × ((SmoothMetric E X × SmoothMetric E X) × E) →
      SmoothMetric E X × E × E × E :=
    fun t => (t.2.1.2,t.1.1,t.1.2.2,t.1.2.2)
  let R : (E × E × E) × ((SmoothMetric E X × SmoothMetric E X) × E) →
      SmoothMetric E X × E × E × E :=
    fun t => (t.2.1.1,t.1.2.1,t.2.2,t.2.2)
  have cL : Continuous L := by
    unfold L
    fun_prop
  have cR : Continuous R := by
    unfold R
    fun_prop
  have hlt : testValue m.2 p (z,0,0) < testValue m.1 q (w,v,v) := by
    change m.2.form p z 0 0 < m.1.form q w v v
    have hzero : m.2.form p z 0 0 = 0 := by simp
    rw [hzero]
    exact m.1.positive q w hw v hn
  obtain ⟨d,hd,hd'⟩ := exists_between hlt
  have hl : ∀ᶠ t in 𝓝 a, testValue (L t).1 p (L t).2 < d :=
    ((evalCont m.2 p z 0 0 hz).tendsto.comp (cL.tendsto a)) (Iio_mem_nhds hd)
  have hr : ∀ᶠ t in 𝓝 a, d < testValue (R t).1 q (R t).2 :=
    ((evalCont m.1 q w v v hw).tendsto.comp (cR.tendsto a)) (Ioi_mem_nhds hd')
  filter_upwards [hl,hr] with t ht ht'
  exact lt_trans ht ht'

/-- Compactness of the metric pairs and of the target unit sphere gives
a common operator-norm bound near any source and target coordinate pair. -/
private lemma speedControl [ProperSpace E]
    {K : Set (SmoothMetric E X × SmoothMetric E X)} (hK : IsCompact K)
    (p q : X) {z w : E} (hz : z ∈ (chartAt E p).target)
    (hw : w ∈ (chartAt E q).target) :
    ∃ C : ℝ, 0 < C ∧ ∃ S ∈ 𝓝 z, ∃ T ∈ 𝓝 w,
      ∀ s ∈ S, ∀ t ∈ T, ∀ m ∈ K, ∀ D : E →L[ℝ] E,
        (∀ a : E, m.1.form q t (D a) (D a) = m.2.form p s a a) → ‖D‖ ≤ C := by
  have hnear : ∀ᶠ t in 𝓝 (z,w,(0 : E)),
      ∀ a ∈ K ×ˢ sphere (0 : E) 1, smaller p q t a := by
    refine onCompact (R := smaller p q) (hK.prod (isCompact_sphere (0 : E) 1)) ?_
    rintro ⟨m,v⟩ hv
    exact nearZero p q hz hw m v hv.2
  rw [nhds_prod_eq] at hnear
  obtain ⟨S,hS,A,hA,hSA⟩ := mem_prod_iff.mp hnear
  rw [nhds_prod_eq] at hA
  obtain ⟨T,hT,U,hU,hTU⟩ := mem_prod_iff.mp hA
  obtain ⟨r,hr,hru⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨r⁻¹,inv_pos.mpr hr,S,hS,T,hT,?_⟩
  intro s hs t ht m hm D hD
  apply D.opNorm_le_bound (inv_pos.mpr hr).le
  intro x
  by_contra hn
  have hgt : r⁻¹ * ‖x‖ < ‖D x‖ := lt_of_not_ge hn
  have hdx : 0 < ‖D x‖ :=
    lt_of_le_of_lt (mul_nonneg (inv_pos.mpr hr).le (norm_nonneg x)) hgt
  let u : E := ‖D x‖⁻¹ • x
  let v : E := ‖D x‖⁻¹ • D x
  have hv : v ∈ sphere (0 : E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    dsimp only [v]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hdx),inv_mul_cancel₀ hdx.ne']
  have hu : u ∈ U := by
    apply hru
    rw [Metric.mem_ball,dist_zero_right]
    dsimp only [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hdx),inv_mul_lt_iff₀ hdx]
    simpa only [mul_comm] using (inv_mul_lt_iff₀ hr).mp hgt
  have hstu : (s,t,u) ∈ S ×ˢ A :=
    ⟨hs,hTU (show (t,u) ∈ T ×ˢ U from ⟨ht,hu⟩)⟩
  have hlt : m.2.form p s u u < m.1.form q t v v :=
    hSA hstu (m,v) ⟨hm,hv⟩
  have huv : D u = v := D.map_smul _ _
  have he := hD u
  rw [huv] at he
  exact (ne_of_lt hlt) he.symm

omit [NormedSpace ℝ E] in
private lemma chartBallOpen (p : X) (w : E) (d : ℝ) :
    IsOpen ((chartAt E p).source ∩ (chartAt E p) ⁻¹' ball w d) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hs := (chartAt E p).open_source.mem_nhds hx.1
  have hb : ball w d ∈ 𝓝 (chartAt E p x) := isOpen_ball.mem_nhds hx.2
  exact inter_mem hs (((chartAt E p).continuousOn.continuousAt hs).tendsto hb)

omit [NormedSpace ℝ E] in
private lemma chartBallClosed [ProperSpace E] [T2Space X]
    (q : X) {w : E} {r : ℝ} (ht : closedBall w r ⊆ (chartAt E q).target) :
    IsClosed ((chartAt E q).symm '' closedBall w r) :=
  ((isCompact_closedBall w r).image_of_continuousOn
    ((chartAt E q).continuousOn_symm.mono ht)).isClosed

/-- A first-exit argument keeps the map inside the target chart on a
whole source ball. The mean-value estimate is only used on the ball
up to the first possible exit. -/
private lemma stayInChart [ProperSpace E] [T2Space X]
    (q : X) (F : E → X) (z w : E) {C r d : ℝ}
    (hC : 0 < C) (hd : 0 < d) (hcr : C * r < d)
    (ht : closedBall w (d+d) ⊆ (chartAt E q).target)
    (hc : ∀ t ∈ closedBall z r, ContinuousAt F t)
    (h0 : F z ∈ (chartAt E q).source ∧ dist (chartAt E q (F z)) w < d)
    (hder : ∀ t ∈ closedBall z r, F t ∈ (chartAt E q).source →
      chartAt E q (F t) ∈ closedBall w (d+d) →
      DifferentiableAt ℝ ((chartAt E q) ∘ F) t ∧
      ‖fderiv ℝ ((chartAt E q) ∘ F) t‖ ≤ C) :
    MapsTo F (closedBall z r) ((chartAt E q).symm '' closedBall w (d+d)) := by
  classical
  let b := chartAt E q
  let V : Set X := b.source ∩ b ⁻¹' ball w (d+d)
  let W : Set X := b.symm '' closedBall w (d+d)
  have hV : IsOpen V := chartBallOpen q w (d+d)
  have hW : IsClosed W := chartBallClosed q ht
  have hzV : F z ∈ V :=
    ⟨h0.1,Metric.mem_ball.mpr (lt_trans h0.2 (lt_add_of_pos_right d hd))⟩
  have hVW : V ⊆ W := by
    intro y hy
    exact ⟨b y,ball_subset_closedBall hy.2,b.left_inv hy.1⟩
  intro x hx
  by_contra hxW
  let A : Set E := closedBall z r ∩ F ⁻¹' Vᶜ
  have hxA : x ∈ A := ⟨hx,fun hv => hxW (hVW hv)⟩
  have hac : IsClosed A := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro t htA
    by_cases h : t ∈ closedBall z r
    · have hv : F t ∈ V := by
        by_contra hn
        exact htA ⟨h,hn⟩
      have hn : F ⁻¹' V ∈ 𝓝 t := (hc t h).tendsto (hV.mem_nhds hv)
      apply mem_of_superset hn
      intro s hs hsA
      exact hsA.2 hs
    · have hn : (closedBall z r)ᶜ ∈ 𝓝 t :=
        isClosed_closedBall.isOpen_compl.mem_nhds h
      apply mem_of_superset hn
      intro s hs hsA
      exact hs hsA.1
  have ha : IsCompact A :=
    (isCompact_closedBall z r).of_isClosed_subset hac (fun _ h => h.1)
  obtain ⟨u,hu,hmin⟩ := ha.exists_isMinOn ⟨x,hxA⟩
    (show ContinuousOn (fun t : E => dist t z) A from
      (continuous_id.dist continuous_const).continuousOn)
  let ρ := dist u z
  have hρ : 0 < ρ := by
    apply dist_pos.mpr
    intro he
    have huv : F u ∈ V := by
      rw [he]
      exact hzV
    exact hu.2 huv
  have hρr : ρ ≤ r := Metric.mem_closedBall.mp hu.1
  have hsub : closedBall z ρ ⊆ closedBall z r := closedBall_subset_closedBall hρr
  have hball : MapsTo F (ball z ρ) W := by
    intro t ht'
    apply hVW
    by_contra hn
    have htA : t ∈ A := ⟨hsub (ball_subset_closedBall ht'),hn⟩
    have hle : ρ ≤ dist t z := hmin htA
    exact (not_lt_of_ge hle) (Metric.mem_ball.mp ht')
  have hclosed : MapsTo F (closedBall z ρ) W := by
    intro t ht'
    have hcl : t ∈ closure (ball z ρ) := by
      rw [closure_ball z hρ.ne']
      exact ht'
    by_contra hn
    have hpre : F ⁻¹' Wᶜ ∈ 𝓝 t :=
      (hc t (hsub ht')).tendsto (hW.isOpen_compl.mem_nhds hn)
    have hint : t ∈ interior (F ⁻¹' Wᶜ) := mem_interior_iff_mem_nhds.mpr hpre
    obtain ⟨s,hs,hb⟩ := (_root_.mem_closure_iff.mp hcl)
      (interior (F ⁻¹' Wᶜ)) isOpen_interior hint
    have hout : s ∈ F ⁻¹' Wᶜ := interior_subset hs
    change F s ∉ W at hout
    exact hout (hball hb)
  have hdata (t : E) (ht' : t ∈ closedBall z ρ) :
      F t ∈ b.source ∧ b (F t) ∈ closedBall w (d+d) := by
    obtain ⟨v,hv,he⟩ := hclosed ht'
    change b.symm v = F t at he
    rw [← he,b.right_inv (ht hv)]
    exact ⟨b.map_target (ht hv),hv⟩
  have hdf (t : E) (ht' : t ∈ closedBall z ρ) :=
    hder t (hsub ht') (hdata t ht').1 (hdata t ht').2
  have huρ : u ∈ closedBall z ρ := Metric.mem_closedBall.mpr le_rfl
  have hzρ : z ∈ closedBall z ρ := mem_closedBall_self hρ.le
  have hmv := (convex_closedBall z ρ).norm_image_sub_le_of_norm_fderiv_le
    (fun t ht' => (hdf t ht').1) (fun t ht' => (hdf t ht').2) hzρ huρ
  have hbound : dist (b (F u)) (b (F z)) ≤ C * dist u z := by
    simpa only [Function.comp_apply,← dist_eq_norm,dist_comm] using hmv
  have hsmall : dist (b (F u)) (b (F z)) < d :=
    lt_of_le_of_lt (hbound.trans (mul_le_mul_of_nonneg_left hρr hC.le)) hcr
  have hfu : F u ∈ V :=
    ⟨(hdata u huρ).1,Metric.mem_ball.mpr
      ((dist_triangle (b (F u)) (b (F z)) w).trans_lt (add_lt_add hsmall h0.2))⟩
  exact hu.2 hfu

private def controlled (K : Set (SmoothMetric E X × SmoothMetric E X)) : Set (X → X) :=
  {f | Continuous f ∧ ∃ m ∈ K, PullsBack m.1 m.2 f}

/-- Uniform local control with a closed target neighborhood. The closed
neighborhood also controls pointwise limits of the family. -/
private lemma control [ProperSpace E] [FiniteDimensional ℝ E] [T2Space X]
    {K : Set (SmoothMetric E X × SmoothMetric E X)} (hK : IsCompact K)
    (x y : X) {U : Set X} (hU : U ∈ 𝓝 y) :
    ∃ A ∈ 𝓝 x, ∃ V : Set X, IsOpen V ∧ y ∈ V ∧
      ∃ W : Set X, IsClosed W ∧ W ⊆ U ∧
        ∀ f ∈ controlled K, f x ∈ V → MapsTo f A W := by
  let a := chartAt E x
  let b := chartAt E y
  let z := a x
  let w := b y
  have hx : x ∈ a.source := mem_chart_source E x
  have hy : y ∈ b.source := mem_chart_source E y
  have hz : z ∈ a.target := a.map_source hx
  have hw : w ∈ b.target := b.map_source hy
  obtain ⟨C,hC,S,hS,T,hT,hST⟩ := speedControl hK x y hz hw
  obtain ⟨R,hR,hRS⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (a.open_target.mem_nhds hz) hS)
  have hwU : b.symm ⁻¹' U ∈ 𝓝 w := by
    apply (b.continuousOn_symm.continuousAt (b.open_target.mem_nhds hw)).tendsto
    change U ∈ 𝓝 (b.symm (b y))
    rwa [b.left_inv hy]
  obtain ⟨D,hD,hDT⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (b.open_target.mem_nhds hw) (inter_mem hT hwU))
  let d := D / 2 / 2
  have hd : 0 < d := half_pos (half_pos hD)
  have hdd : d+d < D := by
    dsimp only [d]
    linarith only [hD]
  let r := min (R / 2) (d / C / 2)
  have hr : 0 < r := lt_min (half_pos hR) (half_pos (div_pos hd hC))
  have hrR : r < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
  have hcr : C * r < d := by
    rw [mul_comm C r,← lt_div_iff₀ hC]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self (div_pos hd hC))
  have hs : closedBall z r ⊆ a.target ∩ S :=
    (closedBall_subset_ball hrR).trans hRS
  have ht : closedBall w (d+d) ⊆ b.target ∩ (T ∩ b.symm ⁻¹' U) :=
    (closedBall_subset_ball hdd).trans hDT
  have hbt : closedBall w (d+d) ⊆ b.target := fun _ h => (ht h).1
  let A : Set X := a.source ∩ a ⁻¹' ball z r
  let V : Set X := b.source ∩ b ⁻¹' ball w d
  let W : Set X := b.symm '' closedBall w (d+d)
  have hxA : x ∈ A := ⟨hx,mem_ball_self hr⟩
  have hyV : y ∈ V := ⟨hy,mem_ball_self hd⟩
  refine ⟨A,(chartBallOpen x z r).mem_nhds hxA,V,chartBallOpen y w d,hyV,
    W,chartBallClosed y hbt,?_,?_⟩
  · rintro t ⟨s,hs',rfl⟩
    exact (ht hs').2.2
  · intro f hf hfx
    obtain ⟨cf,m,hm,hpb⟩ := hf
    let F : E → X := fun t => f (a.symm t)
    have hc (t : E) (h : t ∈ closedBall z r) : ContinuousAt F t :=
      (cf.tendsto (a.symm t)).comp
        (a.continuousOn_symm.continuousAt (a.open_target.mem_nhds (hs h).1)).tendsto
    have hstart : F z ∈ b.source ∧ dist (b (F z)) w < d := by
      have he : F z = f x := congrArg f (a.left_inv hx)
      rw [he]
      exact ⟨hfx.1,Metric.mem_ball.mp hfx.2⟩
    have hmap : MapsTo F (closedBall z r) W := by
      refine stayInChart y F z w hC hd hcr hbt hc hstart ?_
      intro t ht' hsource himage
      obtain ⟨L,hL,he⟩ := differential hpb x y t (hs ht').1 hsource
      refine ⟨hL.differentiableAt,?_⟩
      change ‖fderiv ℝ (chartExpression (E := E) x y f) t‖ ≤ C
      rw [hL.fderiv]
      exact hST t (hs ht').2 (b (F t)) (ht himage).2.1 m hm
        (L : E →L[ℝ] E) (fun v => he v v)
    intro t ht'
    have hmem : F (a t) ∈ W := hmap (ball_subset_closedBall ht'.2)
    change f (a.symm (a t)) ∈ W at hmem
    rw [a.left_inv ht'.1] at hmem
    exact hmem

/-- Joint evaluation on the pointwise closure is continuous. -/
private lemma jointEvaluation [ProperSpace E] [FiniteDimensional ℝ E] [T2Space X]
    {K : Set (SmoothMetric E X × SmoothMetric E X)} (hK : IsCompact K) :
    Continuous (fun t : ↥(closure (controlled K)) × X => t.1.val t.2) := by
  classical
  let D : Set (X → X) := closure (controlled K)
  rw [continuous_iff_continuousAt]
  rintro ⟨g,x⟩
  intro U hU
  change U ∈ 𝓝 (g.val x) at hU
  obtain ⟨A,hA,V,hV,hgv,W,hW,hWU,hctl⟩ := control hK x (g.val x) hU
  let B : Set (X → X) := {f | f x ∈ V}
  have ev (t : X) : Continuous (fun f : X → X => f t) := continuous_apply t
  have hB : IsOpen B := hV.preimage (ev x)
  have hval : Continuous (fun f : ↥D => f.val) := continuous_subtype_val
  have hnb : (fun f : ↥D => f.val) ⁻¹' B ∈ 𝓝 g :=
    (hB.preimage hval).mem_nhds hgv
  change (fun t : ↥D × X => t.1.val t.2) ⁻¹' U ∈ 𝓝 (g,x)
  rw [nhds_prod_eq]
  refine mem_prod_iff.mpr ⟨_,hnb,A,hA,?_⟩
  rintro ⟨f,t⟩ ⟨hf,ht⟩
  change f.val t ∈ U
  apply hWU
  by_contra hn
  have hO : IsOpen (B ∩ (fun k : X → X => k t) ⁻¹' Wᶜ) :=
    hB.inter (hW.isOpen_compl.preimage (ev t))
  have hcl : f.val ∈ closure (controlled K) := f.property
  obtain ⟨k,hk,hfam⟩ := (_root_.mem_closure_iff.mp hcl) _ hO ⟨hf,hn⟩
  exact hk.2 (hctl k hfam hk.1 ht)

/-- The pointwise closure is compact by the product theorem. Currying
joint evaluation gives its continuous image in the compact-open space. -/
private lemma compactEnvelope [ProperSpace E] [FiniteDimensional ℝ E]
    [T2Space X] [CompactSpace X]
    {K : Set (SmoothMetric E X × SmoothMetric E X)} (hK : IsCompact K) :
    ∃ A : Set (ContinuousMap X X), IsCompact A ∧
      ∀ f : ContinuousMap X X, (fun x => f x) ∈ controlled K → f ∈ A := by
  let D : Set (X → X) := closure (controlled K)
  have hD : IsCompact D := isClosed_closure.isCompact
  let compactD : CompactSpace (↥D) := isCompact_iff_compactSpace.mp hD
  let e : ContinuousMap ((↥D) × X) X :=
    ⟨fun t => t.1.val t.2,jointEvaluation hK⟩
  refine ⟨Set.range e.curry,isCompact_range e.curry.continuous,?_⟩
  intro f hf
  let k : ↥D := ⟨fun x => f x,subset_closure hf⟩
  exact ⟨k,ContinuousMap.ext fun _ => rfl⟩

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition55
open NzLean.NonlinearHarmonicMetrics.Definition51
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff

/-- Compact-open containment of the diffeomorphisms and their inverses
in the metric-pair step of Lemma 5.26. The group is the project's real
smooth diffeomorphism group of the compact complex fiber. The two
continuous maps represent its forward and inverse permutations.
The metrics are arbitrary smooth real Riemannian metrics. -/
theorem compactClosurePullbackPairs (Y : ComplexManifold.{u})
    [T2Space Y.carrier] [CompactSpace Y.carrier] :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    FiniteDimensional ℝ Y.model →
    ∀ K : Set (SmoothMetric Y.model Y.carrier × SmoothMetric Y.model Y.carrier),
      IsCompact K →
      IsCompact (closure
        {P : ContinuousMap Y.carrier Y.carrier × ContinuousMap Y.carrier Y.carrier |
          ∃ f : Diffeos Y,
            (∀ x : Y.carrier, P.1 x = f.val x) ∧
            (∀ x : Y.carrier, P.2 x = f.val.symm x) ∧
            ∃ h k : SmoothMetric Y.model Y.carrier,
              (h,k) ∈ K ∧ PullsBack h k P.1}) := by
  let realModel : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  refine fun fd K hK => ?_
  let finiteModel : FiniteDimensional ℝ Y.model := fd
  let properModel : ProperSpace Y.model := FiniteDimensional.proper ℝ Y.model
  have hswap : Continuous (fun m : SmoothMetric Y.model Y.carrier ×
      SmoothMetric Y.model Y.carrier => (m.2,m.1)) := by
    fun_prop
  obtain ⟨A,hA,hforward⟩ := compactEnvelope hK
  obtain ⟨B,hB,hbackward⟩ := compactEnvelope (hK.image hswap)
  refine (hA.prod hB).of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ (hA.prod hB).isClosed
  rintro P ⟨f,hf,hg,h,k,hm,hpb⟩
  have hr (x : Y.carrier) : P.1 (P.2 x) = x := by
    rw [hf,hg]
    exact f.val.apply_symm_apply x
  refine ⟨hforward P.1 ?_,hbackward P.2 ?_⟩
  · exact ⟨P.1.continuous,(h,k),hm,hpb⟩
  · exact ⟨P.2.continuous,(k,h),⟨(h,k),hm,rfl⟩,
      inversePullback P.2.continuous hr hpb⟩

end NzLean.NonlinearHarmonicMetrics.CompactOpenMetricPairControl

end