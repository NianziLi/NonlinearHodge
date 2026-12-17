import ComplexFiberBundle.Geometry.Mabuchi.NormalizedMabuchiPullback
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

noncomputable section

open Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace NzLean.NonlinearHarmonicMetrics.MabuchiMetricConnectionUniqueness

/- Li–Sheng, arXiv:2602.13838v3, §5, Harmonic maps to (ℋ₀,g_{L²}),
   equations Mabuchi-metric and Christoffel-symbol, and the proof of
   Proposition 5.27 near line 2212. This module proves the uniqueness
   step for the torsion-free metric connection.

   We use the paper's description ℋ₀ = ℋ/ℝ. A fixed point selects
   affine coordinates on this quotient. Tangent representatives are
   normalized separately using the current Kähler volume. Local
   potentials use the convention dᶜu = -du ∘ J of the parent lemma.
   The imported real axes and complexification are used for integration.
   The finite volume and its full support are proved below. -/

variable {n : ℕ}

def realParts (z : Coord n) : RealCoord n := fun i =>
  if i.2 = true then (z i.1).im else (z i.1).re

private lemma complexify_parts (z : Coord n) :
    complexify (realParts z) = z := by
  funext i
  exact Complex.re_add_im (z i)

private lemma parts_complexify (x : RealCoord n) :
    realParts (complexify x) = x := by
  funext i
  rcases i with ⟨i,b⟩
  cases b <;> simp [realParts, complexify, Complex.mul_re, Complex.mul_im]

private lemma parts_continuous (n : ℕ) : Continuous (realParts (n := n)) := by
  apply continuous_pi
  rintro ⟨i,b⟩
  cases b
  · exact Complex.continuous_re.comp (continuous_apply i)
  · exact Complex.continuous_im.comp (continuous_apply i)

private lemma complexify_continuous (n : ℕ) :
    Continuous (complexify (n := n)) := by
  apply continuous_pi
  intro i
  exact (Complex.continuous_ofReal.comp (continuous_apply (i,false))).add
    ((Complex.continuous_ofReal.comp (continuous_apply (i,true))).mul continuous_const)

/-- The real Hessian in a holomorphic coordinate system. -/
def jet (u : Coord n → ℝ) (z : Coord n) : Bilinear n :=
  fderiv ℝ (fderiv ℝ u) z

/-- The coefficients of ddᶜu. This uses twice the convention of the
    imported ddc, as required for the normalized velocity potentials. -/
def exterior (H : Bilinear n) (a b : Coord n) : ℝ :=
  H b (Complex.I • a) - H a (Complex.I • b)

def gramEntry (H : Bilinear n) (i j : Fin n × Bool) : ℝ :=
  exterior H (axis i) (Complex.I • axis j)

/-- Leibniz's formula for a principal minor of the real metric matrix. -/
def principalMinor (s : Finset (Fin n × Bool)) (H : Bilinear n) : ℝ :=
  ∑ σ : Equiv.Perm ↥s, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∏ i : ↥s, gramEntry H i.val (σ i).val

/-- The principal-minor criterion for strict positivity of the
    symmetric real metric of a local Kähler potential. -/
def PositiveJet (H : Bilinear n) : Prop :=
  ∀ s : Finset (Fin n × Bool), 0 < principalMinor s H

private lemma sum_at {A ι : Type*} [TopologicalSpace A] {x : A}
    (s : Finset ι) (g : ι → A → ℝ) (h : ∀ i, ContinuousAt (g i) x) :
    ContinuousAt (fun a => ∑ i ∈ s, g i a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private lemma prod_at {A ι : Type*} [TopologicalSpace A] {x : A}
    (s : Finset ι) (g : ι → A → ℝ) (h : ∀ i, ContinuousAt (g i) x) :
    ContinuousAt (fun a => ∏ i ∈ s, g i a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuousAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

private lemma bilinear_eval_at {A : Type*} [TopologicalSpace A]
    {x : A} {F : A → Bilinear n} (h : ContinuousAt F x)
    (a b : Coord n) : ContinuousAt (fun z => F z a b) x :=
  (h.clm_apply (show ContinuousAt (fun _ : A => a) x from continuousAt_const)).clm_apply
    (show ContinuousAt (fun _ : A => b) x from continuousAt_const)

/-- Continuity of each scalar evaluation suffices for the determinant
    polynomial. This also applies to the varying Hessians along a line. -/
private lemma minor_continuous_of_eval {A : Type*} [TopologicalSpace A]
    {x : A} {F : A → Bilinear n} (s : Finset (Fin n × Bool))
    (ev : ∀ a b : Coord n, ContinuousAt (fun z => F z a b) x) :
    ContinuousAt (fun z => principalMinor s (F z)) x := by
  refine sum_at (x := x) (Finset.univ : Finset (Equiv.Perm ↥s))
    (fun σ z => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i : ↥s, gramEntry (F z) i.val (σ i).val) ?_
  intro σ
  refine continuousAt_const.mul ?_
  refine prod_at (x := x) (Finset.univ : Finset ↥s)
    (fun i z => gramEntry (F z) i.val (σ i).val) ?_
  intro i
  let a := axis i.val
  let b := Complex.I • axis (σ i).val
  exact (ev b (Complex.I • a)).sub (ev a (Complex.I • b))

private lemma minor_continuous {A : Type*} [TopologicalSpace A]
    {x : A} {F : A → Bilinear n} (s : Finset (Fin n × Bool))
    (h : ContinuousAt F x) :
    ContinuousAt (fun z => principalMinor s (F z)) x :=
  minor_continuous_of_eval (x := x) (F := F) s (bilinear_eval_at h)

private lemma jet_continuous {u : Coord n → ℝ} {z : Coord n}
    (h : ContDiffAt ℝ ∞ u z) : ContinuousAt (jet u) z := by
  have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ u) z := h.fderiv_right (by simp)
  have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ u)) z :=
    h₁.fderiv_right (by simp)
  exact h₂.continuousAt

private lemma jet_add_line {u v : Coord n → ℝ} {z : Coord n}
    (hu : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ u x)
    (hv : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ v x) (t : ℝ) :
    jet (fun x => u x + t * v x) z = jet u z + t • jet v z := by
  have he : fderiv ℝ (fun x => u x + t * v x) =ᶠ[𝓝 z]
      (fun x => fderiv ℝ u x + t • fderiv ℝ v x) := by
    filter_upwards [hu,hv] with x hx hy
    exact ((hx.differentiableAt (by simp)).hasFDerivAt.add
      ((hy.differentiableAt (by simp)).hasFDerivAt.const_smul t)).fderiv
  have hu₀ : ContDiffAt ℝ ∞ u z := hu.self_of_nhds
  have hv₀ : ContDiffAt ℝ ∞ v z := hv.self_of_nhds
  have hu₁ : ContDiffAt ℝ ∞ (fderiv ℝ u) z := hu₀.fderiv_right (by simp)
  have hv₁ : ContDiffAt ℝ ∞ (fderiv ℝ v) z := hv₀.fderiv_right (by simp)
  have hd : HasFDerivAt (fun x => fderiv ℝ u x + t • fderiv ℝ v x)
      (jet u z + t • jet v z) z :=
    (hu₁.differentiableAt (by simp)).hasFDerivAt.add
      ((hv₁.differentiableAt (by simp)).hasFDerivAt.const_smul t)
  exact (hd.congr_of_eventuallyEq he).fderiv

private lemma jet_sub_const {u : Coord n → ℝ} {z : Coord n}
    (hu : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ u x) (c : ℝ) :
    jet (fun x => u x - c) z = jet u z := by
  have he : fderiv ℝ (fun x => u x - c) =ᶠ[𝓝 z] fderiv ℝ u := by
    filter_upwards [hu] with x hx
    exact ((hx.differentiableAt (by simp)).hasFDerivAt.sub_const c).fderiv
  have hu₀ : ContDiffAt ℝ ∞ u z := hu.self_of_nhds
  have hu₁ : ContDiffAt ℝ ∞ (fderiv ℝ u) z := hu₀.fderiv_right (by simp)
  exact ((hu₁.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq he).fderiv

private lemma exterior_add_line (H L : Bilinear n) (t : ℝ) (a b : Coord n) :
    exterior (H + t • L) a b = exterior H a b + t * exterior L a b := by
  change (H b (Complex.I • a) + t * L b (Complex.I • a)) -
      (H a (Complex.I • b) + t * L a (Complex.I • b)) =
    (H b (Complex.I • a) - H a (Complex.I • b)) +
      t * (L b (Complex.I • a) - L a (Complex.I • b))
  rw [add_sub_add_comm, mul_sub]

private lemma eventually_finite {A ι : Type*} {l : Filter A}
    (s : Finset ι) (P : A → ι → Prop)
    (h : ∀ i ∈ s, ∀ᶠ t in l, P t i) :
    ∀ᶠ t in l, ∀ i ∈ s, P t i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall (by simp)
  | @insert i s _ ih =>
    have h₁ := h i (Finset.mem_insert.mpr (Or.inl rfl))
    have h₂ := ih (fun j hj => h j (Finset.mem_insert.mpr (Or.inr hj)))
    filter_upwards [h₁,h₂] with t ht hu
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ht
    · exact hu j hj

private lemma compact_eventually {A : Type*} [MetricSpace A]
    {S : Set A} (hc : IsCompact S) (P : ℝ → A → Prop)
    (h : ∀ x ∈ S, ∀ᶠ z : ℝ × A in 𝓝 ((0 : ℝ),x), P z.1 z.2) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ S, P t x := by
  classical
  have hex (x : ↥S) : ∃ r : ℝ, 0 < r ∧
      Metric.ball ((0 : ℝ),x.val) r ⊆ {z : ℝ × A | P z.1 z.2} :=
    Metric.mem_nhds_iff.mp (h x.val x.property)
  let r : ↥S → ℝ := fun x => Classical.choose (hex x)
  have hr (x : ↥S) := Classical.choose_spec (hex x)
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover
    (fun x : ↥S => Metric.ball x.val (r x)) (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr
      ⟨⟨x,hx⟩, Metric.mem_ball_self (hr ⟨x,hx⟩).1⟩)
  have h₀ := eventually_finite (l := 𝓝 (0 : ℝ)) s
    (fun t i => t ∈ Metric.ball (0 : ℝ) (r i))
    (fun i _ => Metric.ball_mem_nhds _ (hr i).1)
  filter_upwards [h₀] with t ht
  intro y hy
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hs hy)
  obtain ⟨hm,hxy⟩ := Set.mem_iUnion.mp hx
  have hd : (t,y) ∈ Metric.ball ((0 : ℝ),x.val) (r x) := by
    change max (dist t (0 : ℝ)) (dist y x.val) < r x
    exact max_lt (Metric.mem_ball.mp (ht x hm)) (Metric.mem_ball.mp hxy)
  exact (hr x).2 hd

def changeChart {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    (p q : Y) (z : Coord n) : Coord n :=
  chartAt (Coord n) q ((chartAt (Coord n) p).symm z)

/-- A reference Kähler form specified by smooth strictly plurisubharmonic
    local potentials with pluriharmonic differences on overlaps. The
    smaller open domains allow local primitives in arbitrary charts. -/
structure KahlerAtlas (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] where
  domain : Y → Set (Coord n)
  openDomain : ∀ p, IsOpen (domain p)
  center_mem : ∀ p, chartAt (Coord n) p p ∈ domain p
  inside : ∀ p, domain p ⊆ (chartAt (Coord n) p).target
  potential : Y → Coord n → ℝ
  smooth : ∀ p z, z ∈ domain p → ContDiffAt ℝ ∞ (potential p) z
  positive : ∀ p z, z ∈ domain p → PositiveJet (jet (potential p) z)
  overlap : ∀ p q z, z ∈ domain p →
    (chartAt (Coord n) p).symm z ∈ (chartAt (Coord n) q).source →
    changeChart p q z ∈ domain q → ∀ a b : Coord n,
    exterior (jet (fun x => potential p x - potential q (changeChart p q x)) z) a b = 0

def basePoint (Y : Type*) [TopologicalSpace Y] [ConnectedSpace Y] : Y :=
  Classical.choice (inferInstance : Nonempty Y)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [ConnectedSpace Y]

def Regular (u : Y → ℝ) : Prop :=
  Continuous u ∧ ∀ (p : Y) (z : Coord n), z ∈ (chartAt (Coord n) p).target →
    ContDiffAt ℝ ∞ (u ∘ (chartAt (Coord n) p).symm) z

/-- The affine representative of a smooth function modulo constants. -/
def gauge (u : Y → ℝ) : Y → ℝ := fun y => u y - u (basePoint Y)

lemma gauge_eq_iff (u v : Y → ℝ) :
    gauge u = gauge v ↔ ∃ c : ℝ, ∀ y, u y = v y + c := by
  constructor
  · intro h
    refine ⟨u (basePoint Y) - v (basePoint Y), ?_⟩
    intro y
    have he := congrFun h y
    unfold gauge at he
    linarith only [he]
  · rintro ⟨c,hc⟩
    funext y
    simp only [gauge, hc, add_sub_add_right_eq_sub]

private lemma gauge_add (u v : Y → ℝ) : gauge (u + v) = gauge u + gauge v := by
  funext y
  exact add_sub_add_comm (u y) (v y) (u (basePoint Y)) (v (basePoint Y))

private lemma gauge_smul (a : ℝ) (u : Y → ℝ) : gauge (a • u) = a • gauge u := by
  funext y
  exact (mul_sub a (u y) (u (basePoint Y))).symm

private lemma regular_gauge {u : Y → ℝ} (hu : Regular (n := n) u) :
    Regular (n := n) (gauge u) :=
  ⟨hu.1.sub continuous_const, fun p z hz => (hu.2 p z hz).sub contDiffAt_const⟩

def readCoord (p : Y) (x : RealCoord n) : Y :=
  (chartAt (Coord n) p).symm (complexify x)

def chartOrigin (p : Y) : RealCoord n := realParts (chartAt (Coord n) p p)

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [T2Space Y] [CompactSpace Y]

section Atlas

variable (K : KahlerAtlas n Y)

def localPotential (u : Y → ℝ) (p : Y) (z : Coord n) : ℝ :=
  K.potential p z + u ((chartAt (Coord n) p).symm z)

/-- Adding a global potential leaves every transition difference unchanged. -/
lemma unchanged_overlap (u : Y → ℝ) (p q : Y) (z : Coord n)
    (h : (chartAt (Coord n) p).symm z ∈ (chartAt (Coord n) q).source) :
    localPotential K u p z - localPotential K u q (changeChart p q z) =
      K.potential p z - K.potential q (changeChart p q z) := by
  unfold localPotential changeChart
  rw [(chartAt (Coord n) q).left_inv h, add_sub_add_right_eq_sub]

private lemma local_regular {u : Y → ℝ} (hu : Regular (n := n) u)
    (p : Y) {z : Coord n} (hz : z ∈ K.domain p) :
    ContDiffAt ℝ ∞ (localPotential K u p) z :=
  (K.smooth p z hz).add (hu.2 p z (K.inside p hz))

private lemma radius_exists (p : Y) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (chartOrigin (n := n) p) r ⊆
      complexify ⁻¹' K.domain p := by
  have h₀ : complexify (chartOrigin (n := n) p) ∈ K.domain p := by
    rw [chartOrigin, complexify_parts]
    exact K.center_mem p
  have hn : complexify ⁻¹' K.domain p ∈ 𝓝 (chartOrigin (n := n) p) :=
    (complexify_continuous n).continuousAt ((K.openDomain p).mem_nhds h₀)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
  exact ⟨r/2, half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hs⟩

def chartRadius (p : Y) : ℝ := Classical.choose (radius_exists K p)

def disk (p : Y) : Set (RealCoord n) :=
  Metric.ball (chartOrigin p) (chartRadius K p)

def chartBox (p : Y) : Set (RealCoord n) :=
  Metric.closedBall (chartOrigin p) (chartRadius K p)

private lemma disk_open (p : Y) : IsOpen (disk K p) := Metric.isOpen_ball

private lemma box_compact (p : Y) : IsCompact (chartBox K p) :=
  isCompact_closedBall _ _

private lemma disk_subset (p : Y) : disk K p ⊆ chartBox K p :=
  Metric.ball_subset_closedBall

private lemma box_inside (p : Y) {x : RealCoord n} (hx : x ∈ chartBox K p) :
    complexify x ∈ K.domain p :=
  (Classical.choose_spec (radius_exists K p)).2 hx

def coveredPatch (p : Y) : Set Y := readCoord (n := n) p '' disk K p

private lemma patch_self (p : Y) : p ∈ coveredPatch K p := by
  refine ⟨chartOrigin (n := n) p,
    Metric.mem_ball_self (Classical.choose_spec (radius_exists K p)).1, ?_⟩
  unfold readCoord chartOrigin
  rw [complexify_parts]
  exact (chartAt (Coord n) p).left_inv (mem_chart_source (Coord n) p)

private lemma patch_open (p : Y) : IsOpen (coveredPatch K p) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  let e := chartAt (Coord n) p
  have hd : complexify x ∈ e.target := K.inside p (box_inside K p (disk_subset K p hx))
  have hm : readCoord p x ∈ e.source := e.symm.map_source hd
  have h₁ : realParts (e (readCoord p x)) ∈ disk K p := by
    change realParts (e (e.symm (complexify x))) ∈ disk K p
    rw [e.right_inv hd, parts_complexify]
    exact hx
  have hn : (fun y => realParts (e y)) ⁻¹' disk K p ∈ 𝓝 (readCoord p x) :=
    e.continuousAt hm ((parts_continuous n).continuousAt ((disk_open K p).mem_nhds h₁))
  refine mem_of_superset (inter_mem (e.open_source.mem_nhds hm) hn) ?_
  intro q hq
  refine ⟨realParts (e q), hq.2, ?_⟩
  change e.symm (complexify (realParts (e q))) = q
  rw [complexify_parts, e.left_inv hq.1]

private lemma cover_exists :
    ∃ s : Finset Y, ∀ y : Y, ∃ p ∈ s, y ∈ coveredPatch K p := by
  classical
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (coveredPatch K) (patch_open K)
    (fun y _ => Set.mem_iUnion.mpr ⟨y,patch_self K y⟩)
  refine ⟨s, ?_⟩
  intro y
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ y))
  obtain ⟨hm,hy⟩ := Set.mem_iUnion.mp hp
  exact ⟨p,hm,hy⟩

def selectedCharts : Finset Y := Classical.choose (cover_exists K)

private lemma selected_cover (y : Y) : ∃ p ∈ selectedCharts K, y ∈ coveredPatch K p :=
  Classical.choose_spec (cover_exists K) y

/-- Positivity is tested on compact coordinate balls whose interiors
    cover Y. These are the local potentials of ω_Y + ddᶜu. -/
def PositivePotential (u : Y → ℝ) : Prop :=
  ∀ p ∈ selectedCharts K, ∀ x ∈ chartBox K p,
    PositiveJet (jet (localPotential K u p) (complexify x))

def Admissible (u : Y → ℝ) : Prop :=
  Regular (n := n) u ∧ u (basePoint Y) = 0 ∧ PositivePotential K u

abbrev MabuchiPoint := {u : Y → ℝ // Admissible K u}

def referencePoint : MabuchiPoint K := by
  refine ⟨fun _ => 0, ⟨continuous_const, fun _ _ _ => contDiffAt_const⟩, rfl, ?_⟩
  intro p _ x hx
  have he : localPotential K (fun _ => 0) p = K.potential p :=
    funext fun z => add_zero (K.potential p z)
  rw [he]
  exact K.positive p _ (box_inside K p hx)

lemma gauge_criterion {u : Y → ℝ} (hu : Regular (n := n) u) :
    Admissible K (gauge u) ↔ PositivePotential K u := by
  have he (p : Y) (x : RealCoord n) (hx : x ∈ chartBox K p) :
      jet (localPotential K (gauge u) p) (complexify x) =
        jet (localPotential K u p) (complexify x) := by
    have ht : ∀ᶠ z in 𝓝 (complexify x), ContDiffAt ℝ ∞ (localPotential K u p) z := by
      filter_upwards [(K.openDomain p).mem_nhds (box_inside K p hx)] with z hz
      exact local_regular K hu p hz
    have hf : localPotential K (gauge u) p =
        (fun z => localPotential K u p z - u (basePoint Y)) := by
      funext z
      exact (add_sub_assoc _ _ _).symm
    rw [hf]
    exact jet_sub_const ht _
  constructor
  · intro h p hp x hx
    rw [← he p x hx]
    exact h.2.2 p hp x hx
  · intro h
    refine ⟨regular_gauge hu, sub_self _, ?_⟩
    intro p hp x hx
    rw [he p x hx]
    exact h p hp x hx

end Atlas

variable {K : KahlerAtlas n Y}

/-- Affine variation in the quotient by constants. -/
def potentialLine (w : MabuchiPoint K) (u : Y → ℝ) (t : ℝ) : Y → ℝ :=
  fun y => w.val y + t * gauge u y

private lemma line_jet (w : MabuchiPoint K) {u : Y → ℝ}
    (hu : Regular (n := n) u) (p : Y) (z : Coord n) (hz : z ∈ K.domain p) (t : ℝ) :
    jet (localPotential K (potentialLine w u t) p) z =
      jet (localPotential K w.val p) z + t • jet (u ∘ (chartAt (Coord n) p).symm) z := by
  let e := chartAt (Coord n) p
  have h₁ : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ (localPotential K w.val p) x := by
    filter_upwards [(K.openDomain p).mem_nhds hz] with x hx
    exact local_regular K w.property.1 p hx
  have h₂ : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ (gauge u ∘ e.symm) x := by
    filter_upwards [(K.openDomain p).mem_nhds hz] with x hx
    exact (regular_gauge hu).2 p x (K.inside p hx)
  have h₃ : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ (u ∘ e.symm) x := by
    filter_upwards [(K.openDomain p).mem_nhds hz] with x hx
    exact hu.2 p x (K.inside p hx)
  have hg : jet (gauge u ∘ e.symm) z = jet (u ∘ e.symm) z :=
    jet_sub_const h₃ (u (basePoint Y))
  have he : localPotential K (potentialLine w u t) p =
      (fun x => localPotential K w.val p x + t * (gauge u ∘ e.symm) x) := by
    funext x
    exact (add_assoc _ _ _).symm
  rw [he, jet_add_line h₁ h₂ t, hg]

private lemma positive_near (w : MabuchiPoint K) {u : Y → ℝ}
    (hu : Regular (n := n) u) (p : Y) (hp : p ∈ selectedCharts K)
    (x : RealCoord n) (hx : x ∈ chartBox K p) :
    ∀ᶠ a : ℝ × RealCoord n in 𝓝 ((0 : ℝ),x),
      PositiveJet (jet (localPotential K (potentialLine w u a.1) p) (complexify a.2)) := by
  let q : ℝ × RealCoord n → Coord n := fun a => complexify a.2
  let L : ℝ × RealCoord n → Bilinear n := fun a =>
    jet (localPotential K w.val p) (q a) +
      a.1 • jet (u ∘ (chartAt (Coord n) p).symm) (q a)
  have hd := box_inside K p hx
  have hq : ContinuousAt q ((0 : ℝ),x) :=
    ((complexify_continuous n).comp continuous_snd).continuousAt
  have h₁ := jet_continuous (local_regular K w.property.1 p hd)
  have h₂ := jet_continuous (hu.2 p (complexify x) (K.inside p hd))
  have hA : ContinuousAt (fun a => jet (localPotential K w.val p) (q a))
      ((0 : ℝ),x) := by
    intro U hU
    exact hq (h₁ hU)
  have hB : ContinuousAt (fun a => jet (u ∘ (chartAt (Coord n) p).symm) (q a))
      ((0 : ℝ),x) := by
    intro U hU
    exact hq (h₂ hU)
  have ht : ContinuousAt (fun a : ℝ × RealCoord n => a.1) ((0 : ℝ),x) :=
    continuous_fst.continuousAt
  have hL (a b : Coord n) :
      ContinuousAt (fun z => L z a b) ((0 : ℝ),x) := by
    change ContinuousAt (fun z : ℝ × RealCoord n =>
      jet (localPotential K w.val p) (q z) a b +
        z.1 * jet (u ∘ (chartAt (Coord n) p).symm) (q z) a b) ((0 : ℝ),x)
    exact (bilinear_eval_at hA a b).add (ht.mul (bilinear_eval_at hB a b))
  have h₀ : L (0,x) = jet (localPotential K w.val p) (complexify x) := by
    have he : potentialLine w u 0 = w.val := by
      funext y
      simp only [potentialLine, zero_mul, add_zero]
    have hj := line_jet w hu p (complexify x) hd 0
    rw [he] at hj
    exact hj.symm
  have hm (s : Finset (Fin n × Bool)) :
      ∀ᶠ a in 𝓝 ((0 : ℝ),x), 0 < principalMinor s (L a) := by
    have hi : 0 < principalMinor s (L (0,x)) := by
      rw [h₀]
      exact w.property.2.2 p hp x hx s
    exact (minor_continuous_of_eval (x := ((0 : ℝ),x)) (F := L) s hL)
      (Ioi_mem_nhds hi)
  have hall := eventually_finite (l := 𝓝 ((0 : ℝ),x))
    (Finset.univ : Finset (Finset (Fin n × Bool)))
    (fun a s => 0 < principalMinor s (L a)) (fun s _ => hm s)
  have hdom : ∀ᶠ a in 𝓝 ((0 : ℝ),x), q a ∈ K.domain p :=
    hq ((K.openDomain p).mem_nhds hd)
  filter_upwards [hall,hdom] with a ha hb
  rw [line_jet w hu p (complexify a.2) hb a.1]
  exact fun s => ha s (Finset.mem_univ _)

/-- Compactness makes the interval of positivity uniform over Y.
    The local primitive description preserves closedness and the
    reference class throughout the variation. -/
lemma line_inside (w : MabuchiPoint K) {u : Y → ℝ} (hu : Regular (n := n) u) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Admissible K (potentialLine w u t) := by
  have h := eventually_finite (l := 𝓝 (0 : ℝ)) (selectedCharts K)
    (fun t p => ∀ x ∈ chartBox K p,
      PositiveJet (jet (localPotential K (potentialLine w u t) p) (complexify x)))
    (fun p hp => compact_eventually (box_compact K p)
      (fun t x => PositiveJet (jet (localPotential K (potentialLine w u t) p) (complexify x)))
      (positive_near w hu p hp))
  filter_upwards [h] with t ht
  refine ⟨⟨w.property.1.1.add (continuous_const.mul (regular_gauge hu).1), ?_⟩, ?_, ht⟩
  · intro p z hz
    exact (w.property.1.2 p z hz).add
      (contDiffAt_const.mul ((regular_gauge hu).2 p z hz))
  · simp [potentialLine, gauge, w.property.2.1]

/-- A total parametrization of the germ of the affine line in ℋ₀. -/
def chartCurve (w : MabuchiPoint K) (u : Y → ℝ) (t : ℝ) : MabuchiPoint K := by
  classical
  exact if h : Admissible K (potentialLine w u t) then ⟨potentialLine w u t,h⟩ else w

lemma curve_near (w : MabuchiPoint K) {u : Y → ℝ} (hu : Regular (n := n) u) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (chartCurve w u t).val = potentialLine w u t := by
  classical
  filter_upwards [line_inside w hu] with t ht
  simp only [chartCurve, dite_eq_left ht]

lemma curve_zero (w : MabuchiPoint K) {u : Y → ℝ} (hu : Regular (n := n) u) :
    chartCurve w u 0 = w := by
  apply Subtype.ext
  refine (curve_near w hu).self_of_nhds.trans ?_
  funext y
  simp [potentialLine]

lemma curve_form (w : MabuchiPoint K) {u : Y → ℝ} (hu : Regular (n := n) u)
    (p : Y) (z : Coord n) (hz : z ∈ K.domain p) (a b : Coord n) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      exterior (jet (localPotential K (chartCurve w u t).val p) z) a b =
        exterior (jet (localPotential K w.val p) z) a b +
          t * exterior (jet (u ∘ (chartAt (Coord n) p).symm) z) a b := by
  filter_upwards [curve_near w hu] with t ht
  rw [ht, line_jet w hu p z hz t, exterior_add_line]

/-- The affine variation has precisely the form velocity ddᶜu. -/
lemma curve_form_derivative (w : MabuchiPoint K) {u : Y → ℝ}
    (hu : Regular (n := n) u) (p : Y) (z : Coord n) (hz : z ∈ K.domain p)
    (a b : Coord n) :
    HasDerivAt (fun t => exterior (jet (localPotential K (chartCurve w u t).val p) z) a b)
      (exterior (jet (u ∘ (chartAt (Coord n) p).symm) z) a b) 0 := by
  let c := exterior (jet (localPotential K w.val p) z) a b
  let d := exterior (jet (u ∘ (chartAt (Coord n) p).symm) z) a b
  have hd : HasDerivAt (fun t : ℝ => c + t * d) d 0 := by
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
  exact hd.congr_of_eventuallyEq (curve_form w hu p z hz a b)

section Volume

private abbrev euclideanVolume (n : ℕ) : Measure (RealCoord n) :=
  Measure.pi (fun _ : Fin n × Bool => (volume : Measure ℝ))

/-- The Riemannian volume density sqrt(det g), equivalently ωⁿ/n!. -/
def jacobian (w : MabuchiPoint K) (p : Y) (x : RealCoord n) : ℝ :=
  Real.sqrt (principalMinor Finset.univ
    (jet (localPotential K w.val p) (complexify x)))

private lemma jacobian_continuous (w : MabuchiPoint K) (p : Y)
    {x : RealCoord n} (hx : x ∈ chartBox K p) : ContinuousAt (jacobian w p) x := by
  have hj := jet_continuous (local_regular K w.property.1 p (box_inside K p hx))
  have hc : ContinuousAt (complexify (n := n)) x :=
    (complexify_continuous n).continuousAt
  have h : ContinuousAt (fun y => jet (localPotential K w.val p) (complexify y)) x := by
    intro U hU
    exact hc (hj hU)
  have hm := minor_continuous Finset.univ h
  have hs : ContinuousAt Real.sqrt (principalMinor Finset.univ
      (jet (localPotential K w.val p) (complexify x))) :=
    Real.continuous_sqrt.continuousAt
  intro U hU
  exact hm (hs hU)

private lemma jacobian_pos (w : MabuchiPoint K) (p : Y) (hp : p ∈ selectedCharts K)
    {x : RealCoord n} (hx : x ∈ chartBox K p) : 0 < jacobian w p x :=
  Real.sqrt_pos.mpr (w.property.2.2 p hp x hx Finset.univ)

private lemma disk_preimage_open (K : KahlerAtlas n Y) (p : Y) {S : Set Y}
    (hS : IsOpen S) : IsOpen (disk K p ∩ (readCoord (n := n) p ⁻¹' S)) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hs⟩
  have hd := K.inside p (box_inside K p (disk_subset K p hx))
  have hcomplex : ContinuousAt (complexify (n := n)) x :=
    (complexify_continuous n).continuousAt
  have hc : ContinuousAt (readCoord (n := n) p) x := by
    intro U hU
    exact hcomplex (((chartAt (Coord n) p).symm.continuousAt hd) hU)
  exact inter_mem ((disk_open K p).mem_nhds hx) (hc (hS.mem_nhds hs))

variable [MeasurableSpace Y] [BorelSpace Y]

private def cellMap (K : KahlerAtlas n Y) (p : Y) (x : RealCoord n) : Y := by
  classical
  exact if x ∈ disk K p then readCoord p x else p

private lemma cellMap_measurable (K : KahlerAtlas n Y) (p : Y) :
    Measurable (cellMap K p) := by
  classical
  apply measurable_of_isOpen
  intro S hS
  have hd := (disk_preimage_open K p hS).measurableSet
  by_cases h : p ∈ S
  · have he : cellMap K p ⁻¹' S =
        (disk K p ∩ (readCoord (n := n) p ⁻¹' S)) ∪ (disk K p)ᶜ := by
      ext x
      by_cases hx : x ∈ disk K p <;> simp [cellMap,hx,h]
    rw [he]
    exact hd.union (disk_open K p).measurableSet.compl
  · have he : cellMap K p ⁻¹' S = disk K p ∩ (readCoord (n := n) p ⁻¹' S) := by
      ext x
      by_cases hx : x ∈ disk K p <;> simp [cellMap,hx,h]
    rw [he]
    exact hd

private def weightedVolume (w : MabuchiPoint K) (p : Y) : Measure (RealCoord n) :=
  (euclideanVolume n).withDensity (fun x => ENNReal.ofReal (jacobian w p x))

private def cellVolume (w : MabuchiPoint K) (p : Y) : Measure Y :=
  Measure.map (cellMap K p) ((weightedVolume w p).restrict (disk K p))

private lemma cell_apply (w : MabuchiPoint K) (p : Y) {S : Set Y} (hS : IsOpen S) :
    cellVolume w p S = weightedVolume w p (disk K p ∩ (readCoord (n := n) p ⁻¹' S)) := by
  classical
  have hm := cellMap_measurable K p
  have he : (cellMap K p ⁻¹' S) ∩ disk K p =
      disk K p ∩ (readCoord (n := n) p ⁻¹' S) := by
    ext x
    by_cases hx : x ∈ disk K p <;> simp [cellMap,hx]
  rw [cellVolume, Measure.map_apply hm hS.measurableSet,
    Measure.restrict_apply (hm hS.measurableSet), he]

private lemma cell_finite (w : MabuchiPoint K) (p : Y) :
    cellVolume w p Set.univ < ⊤ := by
  have hc : ContinuousOn (jacobian w p) (chartBox K p) :=
    fun _ hx => (jacobian_continuous w p hx).continuousWithinAt
  obtain ⟨M,hM⟩ := ((box_compact K p).image_of_continuousOn hc).bddAbove
  have hb : euclideanVolume n (disk K p) < ⊤ :=
    lt_of_le_of_lt (measure_mono (disk_subset K p)) (box_compact K p).measure_lt_top
  have hbound (x : RealCoord n) (hx : x ∈ disk K p) : jacobian w p x ≤ M :=
    hM ⟨x,disk_subset K p hx,rfl⟩
  rw [cell_apply w p isOpen_univ, Set.preimage_univ, Set.inter_univ,
    weightedVolume, withDensity_apply _ (disk_open K p).measurableSet]
  calc
    _ ≤ ∫⁻ _ in disk K p, ENNReal.ofReal M ∂(euclideanVolume n) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (disk_open K p).measurableSet] with x hx
      exact ENNReal.ofReal_le_ofReal (hbound x hx)
    _ < ⊤ := by
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb

private lemma cell_positive (w : MabuchiPoint K) (p : Y) (hp : p ∈ selectedCharts K)
    {S : Set Y} (hS : IsOpen S) (hmeet : (S ∩ coveredPatch K p).Nonempty) :
    0 < cellVolume w p S := by
  obtain ⟨y,hy,hy'⟩ := hmeet
  obtain ⟨x,hx,rfl⟩ := hy'
  let D := disk K p ∩ (readCoord (n := n) p ⁻¹' S)
  have hD : D ∈ 𝓝 x := (disk_preimage_open K p hS).mem_nhds ⟨hx,hy⟩
  have hj := jacobian_pos w p hp (disk_subset K p hx)
  have hl : {z | jacobian w p x / 2 < jacobian w p z} ∈ 𝓝 x :=
    (jacobian_continuous w p (disk_subset K p hx)) (Ioi_mem_nhds (half_lt_self hj))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hD hl)
  have hsub : Metric.ball x r ⊆ D := fun _ h => (hs h).1
  have hb : MeasurableSet (Metric.ball x r) := Metric.isOpen_ball.measurableSet
  have hmass : 0 < euclideanVolume n (Metric.ball x r) :=
    Metric.isOpen_ball.measure_pos (euclideanVolume n) ⟨x,Metric.mem_ball_self hr⟩
  rw [cell_apply w p hS]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [weightedVolume, withDensity_apply _ hb]
  have lower : (∫⁻ _ in Metric.ball x r, ENNReal.ofReal (jacobian w p x / 2)
        ∂(euclideanVolume n)) ≤
      ∫⁻ z in Metric.ball x r, ENNReal.ofReal (jacobian w p z) ∂(euclideanVolume n) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hb] with z hz
    have he : jacobian w p x / 2 < jacobian w p z := (hs hz).2
    exact ENNReal.ofReal_le_ofReal he.le
  rw [setLIntegral_const] at lower
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr
    (mul_ne_zero (ENNReal.ofReal_pos.mpr (half_pos hj)).ne' hmass.ne')) lower

/-- Integrate in disjoint chart pieces. Each successive chart contributes
    only outside the preceding patches, so overlaps are counted once. -/
private def assemble (w : MabuchiPoint K) : List Y → Measure Y
  | [] => 0
  | p :: l => cellVolume w p + (assemble w l).restrict (coveredPatch K p)ᶜ

private lemma assemble_finite (w : MabuchiPoint K) (l : List Y) :
    assemble w l Set.univ < ⊤ := by
  induction l with
  | nil => simp [assemble]
  | cons p l ih =>
    rw [assemble, Measure.add_apply, Measure.restrict_apply MeasurableSet.univ]
    exact ENNReal.add_lt_top.mpr ⟨cell_finite w p,
      lt_of_le_of_lt (measure_mono (Set.subset_univ _)) ih⟩

private lemma assemble_positive (w : MabuchiPoint K) {S : Set Y} (hS : IsOpen S)
    (l : List Y) (hl : ∀ p ∈ l, p ∈ selectedCharts K)
    (hm : ∃ p ∈ l, (S ∩ coveredPatch K p).Nonempty) : 0 < assemble w l S := by
  induction l with
  | nil => simp at hm
  | cons p l ih =>
    rw [assemble, Measure.add_apply, Measure.restrict_apply hS.measurableSet]
    by_cases h : (S ∩ coveredPatch K p).Nonempty
    · exact lt_of_lt_of_le (cell_positive w p (hl p (by simp)) hS h)
        (le_add_of_nonneg_right bot_le)
    · have he : S ∩ (coveredPatch K p)ᶜ = S := by
        apply Set.Subset.antisymm Set.inter_subset_left
        intro y hy
        exact ⟨hy,fun hx => h ⟨y,hy,hx⟩⟩
      rw [he]
      obtain ⟨q,hq,hq'⟩ := hm
      have hmem : q ∈ l := by
        rcases List.mem_cons.mp hq with hqp | hq
        · subst q
          exact (h hq').elim
        · exact hq
      have hi := ih (fun a ha => hl a (List.mem_cons.mpr (Or.inr ha))) ⟨q,hmem,hq'⟩
      exact lt_of_lt_of_le hi (le_add_of_nonneg_left bot_le)

def rawVolume (w : MabuchiPoint K) : Measure Y :=
  assemble w (selectedCharts K).toList

private lemma raw_positive (w : MabuchiPoint K) {S : Set Y}
    (ho : IsOpen S) (hs : S.Nonempty) : 0 < rawVolume w S := by
  obtain ⟨y,hy⟩ := hs
  obtain ⟨p,hp,hyp⟩ := selected_cover K y
  exact assemble_positive w ho (selectedCharts K).toList
    (fun _ h => Finset.mem_toList.mp h) ⟨p,Finset.mem_toList.mpr hp,y,hy,hyp⟩

/-- Probability normalization cancels the factorial and gives ωⁿ/V. -/
def kahlerVolume (w : MabuchiPoint K) : Measure Y :=
  (rawVolume w Set.univ)⁻¹ • rawVolume w

lemma volume_mass (w : MabuchiPoint K) : kahlerVolume w Set.univ = 1 := by
  have h₀ := raw_positive w isOpen_univ ⟨basePoint Y,Set.mem_univ _⟩
  have hfin : rawVolume w Set.univ < ⊤ := assemble_finite w _
  rw [kahlerVolume, Measure.smul_apply, smul_eq_mul, mul_comm]
  exact ENNReal.mul_inv_cancel h₀.ne' hfin.ne

lemma volume_positive (w : MabuchiPoint K) {S : Set Y}
    (ho : IsOpen S) (hs : S.Nonempty) : 0 < kahlerVolume w S := by
  have hn : (rawVolume w Set.univ)⁻¹ ≠ 0 := by
    intro h
    have he := volume_mass w
    simp [kahlerVolume,h] at he
  rw [kahlerVolume, Measure.smul_apply, smul_eq_mul]
  exact pos_iff_ne_zero.mpr (mul_ne_zero hn (raw_positive w ho hs).ne')

private lemma integrable_of_continuous (w : MabuchiPoint K) {u : Y → ℝ}
    (hu : Continuous u) : Integrable u (kahlerVolume w) := by
  letI : IsFiniteMeasure (kahlerVolume w) := ⟨by simp [volume_mass]⟩
  exact integrableOn_univ.mp (hu.continuousOn.integrableOn_compact isCompact_univ)

private lemma integral_of_real_const (w : MabuchiPoint K) (c : ℝ) :
    (∫ _ : Y, c ∂(kahlerVolume w)) = c := by
  rw [integral_const]
  change (kahlerVolume w Set.univ).toReal * c = c
  rw [volume_mass]
  simp

/-- The actual smooth mean-zero tangent potentials at the varying form. -/
def tangentSpace (w : MabuchiPoint K) : Submodule ℝ (Y → ℝ) where
  carrier := {u | Regular (n := n) u ∧ (∫ y, u y ∂(kahlerVolume w)) = 0}
  zero_mem' := by
    change Regular (n := n) (fun _ : Y => (0 : ℝ)) ∧
      (∫ _ : Y, (0 : ℝ) ∂(kahlerVolume w)) = 0
    exact ⟨⟨continuous_const,fun _ _ _ => contDiffAt_const⟩, by simp⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨⟨hf.1.1.add hg.1.1,
      fun p z hz => (hf.1.2 p z hz).add (hg.1.2 p z hz)⟩, ?_⟩
    change (∫ y, f y + g y ∂(kahlerVolume w)) = 0
    rw [integral_add (integrable_of_continuous w hf.1.1)
      (integrable_of_continuous w hg.1.1), hf.2, hg.2, add_zero]
  smul_mem' := by
    intro a f hf
    change Regular (n := n) (fun y => a * f y) ∧
      (∫ y, a * f y ∂(kahlerVolume w)) = 0
    refine ⟨⟨continuous_const.mul hf.1.1,
      fun p z hz => contDiffAt_const.mul (hf.1.2 p z hz)⟩, ?_⟩
    rw [integral_const_mul, hf.2, mul_zero]

abbrev E (w : MabuchiPoint K) := ↥(tangentSpace w)

lemma tangent_spec (w : MabuchiPoint K) (f : E w) :
    Regular (n := n) f.val ∧ (∫ y, f.val y ∂(kahlerVolume w)) = 0 :=
  f.property

def pairing (w : MabuchiPoint K) (f k : E w) : ℝ :=
  ∫ y, f.val y * k.val y ∂(kahlerVolume w)

private lemma pairing_symm (w : MabuchiPoint K) (f k : E w) :
    pairing w f k = pairing w k f := by
  unfold pairing
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => mul_comm (f.val y) (k.val y)

private lemma pairing_sub (w : MabuchiPoint K) (f g k : E w) :
    pairing w (f - g) k = pairing w f k - pairing w g k := by
  unfold pairing
  change (∫ y, (f.val y - g.val y) * k.val y ∂(kahlerVolume w)) = _
  simp only [sub_mul]
  have hf := (tangent_spec w f).1.1
  have hg := (tangent_spec w g).1.1
  have hk := (tangent_spec w k).1.1
  exact integral_sub (integrable_of_continuous w (hf.mul hk))
    (integrable_of_continuous w (hg.mul hk))

/-- Continuity and full support upgrade vanishing of the integral
    of the square to pointwise vanishing. -/
lemma pairing_self_eq_zero (w : MabuchiPoint K) (f : E w)
    (h : pairing w f f = 0) : f = 0 := by
  have hc : Continuous f.val := (tangent_spec w f).1.1
  have hi := integrable_of_continuous w (hc.mul hc)
  have hae : ∀ᵐ y ∂(kahlerVolume w), f.val y * f.val y = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y => mul_self_nonneg (f.val y)) hi).mp h
  have hz : kahlerVolume w {y | f.val y * f.val y ≠ 0} = 0 := ae_iff.mp hae
  apply Subtype.ext
  funext y
  change f.val y = 0
  by_contra hy
  have ho : IsOpen {z | f.val z * f.val z ≠ 0} :=
    (isClosed_eq (hc.mul hc)
      (show Continuous (fun _ : Y => (0 : ℝ)) from continuous_const)).isOpen_compl
  exact (volume_positive w ho ⟨y,mul_ne_zero hy hy⟩).ne' hz

def center (w : MabuchiPoint K) (u : Y → ℝ) : Y → ℝ :=
  fun y => u y - ∫ z, u z ∂(kahlerVolume w)

private lemma cancel_common (a b c : ℝ) : (a - c) - (b - c) = a - b := by
  linarith

lemma center_mem (w : MabuchiPoint K) {u : Y → ℝ} (hu : Regular (n := n) u) :
    center w u ∈ tangentSpace w := by
  let c := ∫ z, u z ∂(kahlerVolume w)
  change Regular (n := n) (fun y => u y - c) ∧
    (∫ y, u y - c ∂(kahlerVolume w)) = 0
  refine ⟨⟨hu.1.sub continuous_const,
    fun p z hz => (hu.2 p z hz).sub contDiffAt_const⟩, ?_⟩
  rw [integral_sub (integrable_of_continuous w hu.1)
    (integrable_of_continuous w (show Continuous (fun _ : Y => c) from continuous_const)),
    integral_of_real_const]
  exact sub_self _

lemma center_tangent (w : MabuchiPoint K) (f : E w) : center w f.val = f.val := by
  funext y
  simp only [center, (tangent_spec w f).2, sub_zero]

omit [BorelSpace Y] in
lemma gauge_center (w : MabuchiPoint K) (u : Y → ℝ) : gauge (center w u) = gauge u := by
  funext y
  exact cancel_common (u y) (u (basePoint Y)) (∫ z, u z ∂(kahlerVolume w))

lemma center_gauge (w : MabuchiPoint K) {u : Y → ℝ} (hu : Regular (n := n) u) :
    center w (gauge u) = center w u := by
  funext y
  unfold center gauge
  rw [integral_sub (integrable_of_continuous w hu.1)
    (integrable_of_continuous w
      (show Continuous (fun _ : Y => u (basePoint Y)) from continuous_const)),
    integral_of_real_const]
  exact cancel_common _ _ _

/-- The two concrete sections of the quotient by constants are mutually
    inverse. The normalized tangent representative is unique. -/
def tangentCoordinates (w : MabuchiPoint K) :
    E w ≃ {u : Y → ℝ // Regular (n := n) u ∧ u (basePoint Y) = 0} where
  toFun f := ⟨gauge f.val, regular_gauge (tangent_spec w f).1, sub_self _⟩
  invFun u := ⟨center w u.val, center_mem w u.property.1⟩
  left_inv := by
    intro f
    apply Subtype.ext
    change center w (gauge f.val) = f.val
    rw [center_gauge w (tangent_spec w f).1, center_tangent]
  right_inv := by
    intro u
    apply Subtype.ext
    change gauge (center w u.val) = u.val
    rw [gauge_center]
    funext y
    simp only [gauge, u.property.2, sub_zero]

/-- Velocity in the affine quotient chart. -/
def RepresentsVelocity (w : MabuchiPoint K) (γ : ℝ → MabuchiPoint K) (f : E w) : Prop :=
  γ 0 = w ∧ ∀ y : Y, HasDerivAt (fun t => (γ t).val y) (gauge f.val y) 0

lemma velocity_unique (w : MabuchiPoint K) (γ : ℝ → MabuchiPoint K)
    (f g : E w) (hf : RepresentsVelocity w γ f) (hg : RepresentsVelocity w γ g) :
    f = g := by
  apply (tangentCoordinates w).injective
  apply Subtype.ext
  funext y
  exact (hf.2 y).unique (hg.2 y)

lemma curve_velocity (w : MabuchiPoint K) (f : E w) :
    RepresentsVelocity w (chartCurve w f.val) f := by
  refine ⟨curve_zero w (tangent_spec w f).1, ?_⟩
  intro y
  have hd : HasDerivAt (fun t : ℝ => w.val y + t * gauge f.val y)
      (gauge f.val y) 0 := by
    simpa only [id_eq,one_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (gauge f.val y)).const_add (w.val y)
  apply hd.congr_of_eventuallyEq
  filter_upwards [curve_near w (tangent_spec w f).1] with t ht
  exact congrFun ht y

section Families

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Joint smooth evaluation in a finite-dimensional parameter and the
    fiber charts describes smooth families of smooth potentials. -/
def Joint (U : Set T) (F : T → Y → ℝ) : Prop :=
  ∀ p : Y, ContDiffOn ℝ ∞ (fun q : T × Coord n =>
    F q.1 ((chartAt (Coord n) p).symm q.2))
    (U ×ˢ (chartAt (Coord n) p).target)

def Plot (U : Set T) (γ : T → MabuchiPoint K) : Prop :=
  Joint (n := n) U (fun t => (γ t).val)

omit [ConnectedSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [T2Space Y]
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private lemma joint_fixed (U : Set T) {u : Y → ℝ} (hu : Regular (n := n) u) :
    Joint (n := n) U (fun _ => u) := by
  intro p
  let e := chartAt (Coord n) p
  have h : ContDiffOn ℝ ∞ (u ∘ e.symm) e.target :=
    fun z hz => (hu.2 p z hz).contDiffWithinAt
  have hs : ContDiffOn ℝ ∞ (fun q : T × Coord n => q.2) (U ×ˢ e.target) :=
    contDiff_snd.contDiffOn
  exact h.comp hs (fun _ hq => hq.2)

private lemma joint_add {U : Set T} {F G : T → Y → ℝ}
    (hF : Joint (n := n) U F) (hG : Joint (n := n) U G) :
    Joint (n := n) U (fun t => F t + G t) :=
  fun p => (hF p).add (hG p)

private lemma joint_mul {U : Set T} {F : T → Y → ℝ} {a : T → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hF : Joint (n := n) U F) :
    Joint (n := n) U (fun t => a t • F t) := by
  intro p
  have hf : ContDiffOn ℝ ∞ (fun q : T × Coord n => q.1)
      (U ×ˢ (chartAt (Coord n) p).target) := contDiff_fst.contDiffOn
  exact (ha.comp hf (fun _ h => h.1)).mul (hF p)

end Families

lemma curve_plot (w : MabuchiPoint K) (f : E w) :
    ∃ U ∈ 𝓝 (0 : ℝ), IsOpen U ∧ Plot U (chartCurve w f.val) := by
  have h : {t | (chartCurve w f.val t).val = potentialLine w f.val t} ∈ 𝓝 (0 : ℝ) :=
    curve_near w (tangent_spec w f).1
  obtain ⟨U,hsub,ho,h₀⟩ := mem_nhds_iff.mp h
  refine ⟨U,ho.mem_nhds h₀,ho,?_⟩
  have hA := joint_fixed U w.property.1
  have hB := joint_fixed U (regular_gauge (tangent_spec w f).1)
  have hC := joint_mul
    (show ContDiffOn ℝ ∞ (fun t : ℝ => t) U from contDiff_id.contDiffOn) hB
  intro p
  apply (joint_add hA hC p).congr
  intro q hq
  have he : (chartCurve w f.val q.1).val = potentialLine w f.val q.1 := hsub hq.1
  exact congrFun he ((chartAt (Coord n) p).symm q.2)

/-- Smooth real functions on the open potential quotient. -/
def SmoothScalar (a : MabuchiPoint K → ℝ) : Prop :=
  ∀ (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (U : Set T) (γ : T → MabuchiPoint K), IsOpen U → Plot U γ →
    ContDiffOn ℝ ∞ (a ∘ γ) U

/-- Smooth vector fields in the affine quotient coordinates, with
    values represented by the moving mean-zero section. -/
def smoothFields (K : KahlerAtlas n Y) : Submodule ℝ ((w : MabuchiPoint K) → E w) where
  carrier := {X | ∀ (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] (U : Set T) (γ : T → MabuchiPoint K),
    IsOpen U → Plot U γ → Joint (n := n) U (fun t => gauge (X (γ t)).val)}
  zero_mem' := by
    intro T _ _ _ U γ _ _ p
    change ContDiffOn ℝ ∞ (fun _ : T × Coord n => (0 : ℝ) - 0)
      (U ×ˢ (chartAt (Coord n) p).target)
    exact contDiffOn_const
  add_mem' := by
    intro X Z hX hZ T _ _ _ U γ ho hp
    have he : (fun t => gauge (((X + Z) (γ t)).val)) =
        (fun t => gauge (X (γ t)).val + gauge (Z (γ t)).val) :=
      funext fun t => gauge_add (X (γ t)).val (Z (γ t)).val
    rw [he]
    exact joint_add (hX T U γ ho hp) (hZ T U γ ho hp)
  smul_mem' := by
    intro a X hX T _ _ _ U γ ho hp
    have he : (fun t => gauge (((a • X) (γ t)).val)) =
        (fun t => a • gauge (X (γ t)).val) :=
      funext fun t => gauge_smul a (X (γ t)).val
    rw [he]
    exact joint_mul contDiffOn_const (hX T U γ ho hp)

abbrev VF (K : KahlerAtlas n Y) := ↥(smoothFields K)

def multiplyField (a : MabuchiPoint K → ℝ) (ha : SmoothScalar a) (X : VF K) : VF K := by
  refine ⟨fun w => a w • X.val w, ?_⟩
  intro T _ _ _ U γ ho hp
  have he : (fun t => gauge ((a (γ t) • X.val (γ t) : E (γ t)).val)) =
      (fun t => a (γ t) • gauge (X.val (γ t)).val) :=
    funext fun t => gauge_smul (a (γ t)) (X.val (γ t)).val
  rw [he]
  exact joint_mul (ha T U γ ho hp) (X.property T U γ ho hp)

/-- Every tangent potential extends to a smooth field. Its affine
    coordinates are fixed, while its representative is centered at q. -/
def fixedField (w : MabuchiPoint K) (f : E w) : VF K := by
  let X : ∀ q : MabuchiPoint K, E q := fun q =>
    ⟨center q f.val,center_mem q (tangent_spec w f).1⟩
  refine ⟨X, ?_⟩
  intro T _ _ _ U γ ho hp
  have he : (fun t => gauge (X (γ t)).val) = (fun _ : T => gauge f.val) :=
    funext fun t => gauge_center (γ t) f.val
  rw [he]
  exact joint_fixed U (regular_gauge (tangent_spec w f).1)

lemma fixed_at (w : MabuchiPoint K) (f : E w) : (fixedField w f).val w = f := by
  apply Subtype.ext
  exact center_tangent w f

/-- Coordinate derivative of a field in the actual velocity direction. -/
def fieldDerivative (w : MabuchiPoint K) (f : E w) (X : VF K) (y : Y) : ℝ :=
  deriv (fun t => gauge (X.val (chartCurve w f.val t)).val y) 0

lemma fieldDerivative_spec (w : MabuchiPoint K) (f : E w) (X : VF K) (y : Y) :
    HasDerivAt (fun t => gauge (X.val (chartCurve w f.val t)).val y)
      (fieldDerivative w f X y) 0 := by
  obtain ⟨U,hU,ho,hγ⟩ := curve_plot w f
  let e := chartAt (Coord n) y
  have hy : y ∈ e.source := mem_chart_source (Coord n) y
  have hpair : ContDiffOn ℝ ∞ (fun t : ℝ => (t,e y)) U :=
    contDiff_id.contDiffOn.prodMk contDiffOn_const
  have hs : ContDiffOn ℝ ∞
      (fun t => gauge (X.val (chartCurve w f.val t)).val (e.symm (e y))) U :=
    (X.property ℝ U (chartCurve w f.val) ho hγ y).comp hpair
      (fun _ ht => ⟨ht,e.map_source hy⟩)
  rw [e.left_inv hy] at hs
  exact ((hs.contDiffAt hU).differentiableAt (by simp)).hasDerivAt

lemma scalarDerivative_spec (w : MabuchiPoint K) (f : E w)
    (a : MabuchiPoint K → ℝ) (ha : SmoothScalar a) :
    HasDerivAt (fun t => a (chartCurve w f.val t))
      (deriv (fun t => a (chartCurve w f.val t)) 0) 0 := by
  obtain ⟨U,hU,ho,hγ⟩ := curve_plot w f
  exact (((ha ℝ U (chartCurve w f.val) ho hγ).contDiffAt hU).differentiableAt
    (by simp)).hasDerivAt

/-- Lie bracket in the affine potential chart, returned to the
    normalized tangent representative. -/
def fieldBracket (w : MabuchiPoint K) (X Z : VF K) : Y → ℝ :=
  center w (fieldDerivative w (X.val w) Z - fieldDerivative w (Z.val w) X)

/-- A smooth affine covariant derivative. The first argument is a
    tangent vector at w and the second is a smooth vector field.
    The connection rules give linearity, preservation of smooth
    fields and the Leibniz identity. -/
structure Connection (K : KahlerAtlas n Y) where
  cov : ∀ w : MabuchiPoint K, E w →ₗ[ℝ] VF K →ₗ[ℝ] E w
  smooth : ∀ X Z : VF K, (fun w => cov w (X.val w) Z) ∈ smoothFields K
  leibniz : ∀ (w : MabuchiPoint K) (f : E w) (a : MabuchiPoint K → ℝ)
    (ha : SmoothScalar a) (Z : VF K),
    cov w f (multiplyField a ha Z) =
      deriv (fun t => a (chartCurve w f.val t)) 0 • Z.val w + a w • cov w f Z

/-- Vanishing of ∇_X Z - ∇_Z X - [X,Z] for arbitrary smooth fields. -/
def TorsionFree (D : Connection K) : Prop :=
  ∀ (w : MabuchiPoint K) (X Z : VF K),
    (D.cov w (X.val w) Z - D.cov w (Z.val w) X).val = fieldBracket w X Z

/-- Metric differentiation for arbitrary smooth fields in every
    tangent direction. The curve belongs locally to ℋ₀ and has
    velocity f by line_inside, curve_plot and curve_velocity. -/
def MetricCompatible (D : Connection K) : Prop :=
  ∀ (w : MabuchiPoint K) (f : E w) (X Z : VF K),
    HasDerivAt (fun t => pairing (chartCurve w f.val t)
        (X.val (chartCurve w f.val t)) (Z.val (chartCurve w f.val t)))
      (pairing w (D.cov w f X) (Z.val w) + pairing w (X.val w) (D.cov w f Z)) 0

/-- Subtraction cancels the derivative of the scalar in the Leibniz
    rule, giving smooth-function linearity in the field argument. -/
lemma difference_multiply (D₁ D₂ : Connection K) (w : MabuchiPoint K) (f : E w)
    (a : MabuchiPoint K → ℝ) (ha : SmoothScalar a) (Z : VF K) :
    D₁.cov w f (multiplyField a ha Z) - D₂.cov w f (multiplyField a ha Z) =
      a w • (D₁.cov w f Z - D₂.cov w f Z) := by
  rw [D₁.leibniz, D₂.leibniz, add_sub_add_left_eq_sub, smul_sub]

private lemma rearrange_torsion {a b c d : ℝ} (h : a - b = c - d) :
    a - c = b - d := by
  linarith only [h]

private lemma rearrange_metric {a b c d : ℝ} (h : a + b = c + d) :
    a - c = -(b - d) := by
  linarith only [h]

private lemma real_eq_neg_zero {a : ℝ} (h : a = -a) : a = 0 := by
  linarith only [h]

/-- Take the difference in the concrete normalized tangent fiber. -/
private def covDifference (D₁ D₂ : Connection K) (w : MabuchiPoint K)
    (f : E w) (X : VF K) : E w :=
  D₁.cov w f X - D₂.cov w f X

private lemma covDifference_swap (D₁ D₂ : Connection K)
    (ht₁ : TorsionFree D₁) (ht₂ : TorsionFree D₂)
    (w : MabuchiPoint K) (X Z : VF K) :
    covDifference D₁ D₂ w (X.val w) Z = covDifference D₁ D₂ w (Z.val w) X := by
  apply Subtype.ext
  funext y
  have he := congrFun ((ht₁ w X Z).trans (ht₂ w X Z).symm) y
  change (D₁.cov w (X.val w) Z).val y - (D₁.cov w (Z.val w) X).val y =
    (D₂.cov w (X.val w) Z).val y - (D₂.cov w (Z.val w) X).val y at he
  change (D₁.cov w (X.val w) Z).val y - (D₂.cov w (X.val w) Z).val y =
    (D₁.cov w (Z.val w) X).val y - (D₂.cov w (Z.val w) X).val y
  exact rearrange_torsion he

/-- Evaluate the difference on the smooth extension of a tangent
    potential. Independence of the extension is proved below. -/
private def tangentDifference (D₁ D₂ : Connection K) (w : MabuchiPoint K)
    (f h : E w) : E w :=
  covDifference D₁ D₂ w f (fixedField w h)

private lemma tangentDifference_symm (D₁ D₂ : Connection K)
    (ht₁ : TorsionFree D₁) (ht₂ : TorsionFree D₂)
    (w : MabuchiPoint K) (f h : E w) :
    tangentDifference D₁ D₂ w f h = tangentDifference D₁ D₂ w h f := by
  have he := covDifference_swap D₁ D₂ ht₁ ht₂ w (fixedField w f) (fixedField w h)
  rw [fixed_at w f, fixed_at w h] at he
  exact he

/-- Pointwise dependence in the first slot and symmetry give pointwise
    dependence in the second slot, including for arbitrary extensions. -/
private lemma covDifference_tensor (D₁ D₂ : Connection K)
    (ht₁ : TorsionFree D₁) (ht₂ : TorsionFree D₂)
    (w : MabuchiPoint K) (f : E w) (X : VF K) :
    covDifference D₁ D₂ w f X = tangentDifference D₁ D₂ w f (X.val w) := by
  have he := covDifference_swap D₁ D₂ ht₁ ht₂ w (fixedField w f) X
  rw [fixed_at w f] at he
  exact he.trans (tangentDifference_symm D₁ D₂ ht₁ ht₂ w (X.val w) f)

/-- Subtracting the two metric identities makes the paired difference
    antisymmetric in its last two arguments. -/
private lemma tangentDifference_skew (D₁ D₂ : Connection K)
    (hm₁ : MetricCompatible D₁) (hm₂ : MetricCompatible D₂)
    (w : MabuchiPoint K) (f h k : E w) :
    pairing w (tangentDifference D₁ D₂ w f h) k =
      -pairing w (tangentDifference D₁ D₂ w f k) h := by
  have hd := (hm₁ w f (fixedField w h) (fixedField w k)).unique
    (hm₂ w f (fixedField w h) (fixedField w k))
  rw [fixed_at w h, fixed_at w k,
    pairing_symm w h (D₁.cov w f (fixedField w k)),
    pairing_symm w h (D₂.cov w f (fixedField w k))] at hd
  unfold tangentDifference covDifference
  rw [pairing_sub, pairing_sub]
  exact rearrange_metric hd

private lemma tangentDifference_zero (D₁ D₂ : Connection K)
    (ht₁ : TorsionFree D₁) (ht₂ : TorsionFree D₂)
    (hm₁ : MetricCompatible D₁) (hm₂ : MetricCompatible D₂)
    (w : MabuchiPoint K) (f h : E w) : tangentDifference D₁ D₂ w f h = 0 := by
  let A (u v : E w) : E w := tangentDifference D₁ D₂ w u v
  let T (u v k : E w) : ℝ := pairing w (A u v) k
  have symT (u v k : E w) : T u v k = T v u k :=
    congrArg (fun z => pairing w z k) (tangentDifference_symm D₁ D₂ ht₁ ht₂ w u v)
  have skewT (u v k : E w) : T u v k = -T u k v :=
    tangentDifference_skew D₁ D₂ hm₁ hm₂ w u v k
  have zeroT (u v k : E w) : T u v k = 0 := by
    have he : T u v k = -T u v k := by
      calc
        T u v k = T v u k := symT u v k
        _ = -T v k u := skewT v u k
        _ = -T k v u := congrArg (fun a : ℝ => -a) (symT v k u)
        _ = T k u v := (congrArg (fun a : ℝ => -a) (skewT k v u)).trans (neg_neg _)
        _ = T u k v := symT k u v
        _ = -T u v k := skewT u k v
    exact real_eq_neg_zero he
  exact pairing_self_eq_zero w (A f h) (zeroT f h (A f h))

/-- Uniqueness of the torsion-free connection compatible with the
    Mabuchi integral metric on the compact connected Kähler fiber.
    The difference descends to both tangent arguments. Its symmetry
    cycle forces its pairing with every normalized potential to vanish,
    and positive definiteness then forces equality of the connections. -/
theorem uniqueMabuchiConnection (D₁ D₂ : Connection K)
    (ht₁ : TorsionFree D₁) (ht₂ : TorsionFree D₂)
    (hm₁ : MetricCompatible D₁) (hm₂ : MetricCompatible D₂) : D₁ = D₂ := by
  have hcov : D₁.cov = D₂.cov := by
    funext w
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro X
    apply sub_eq_zero.mp
    change covDifference D₁ D₂ w f X = 0
    exact (covDifference_tensor D₁ D₂ ht₁ ht₂ w f X).trans
      (tangentDifference_zero D₁ D₂ ht₁ ht₂ hm₁ hm₂ w f (X.val w))
  cases D₁ with
  | mk c₁ s₁ l₁ =>
    cases D₂ with
    | mk c₂ s₂ l₂ =>
      change c₁ = c₂ at hcov
      cases hcov
      rfl

end Volume

end NzLean.NonlinearHarmonicMetrics.MabuchiMetricConnectionUniqueness

end