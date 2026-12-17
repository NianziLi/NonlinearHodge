import ComplexFiberBundle.Geometry.AssociatedBundles.QuotientBundleChartCompatibility
import ComplexFiberBundle.Geometry.ComplexBundles.SmoothWeights
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Abel

/-
Li–Sheng, arXiv 2602.13838v3, Associated bundles, Corollary 2.36,
line 1068. This is the effective-quotient identification in that corollary.

We use a principal product atlas. Its sections satisfy σⱼ = σᵢ gᵢⱼ.
Tangent vectors are written in centered manifold charts. In the group
factor of a product trivialization we use the left logarithmic velocity.
The connection evaluated on (v,ξ) over (s,g) is Ad(g⁻¹)aᵢ(v) + ξ.
The change of section, its compatibility with the quotient differential,
and the smoothness needed for patching are proved by differentiation.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff
open NzLean.HolomorphicConnections.ReductionCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.ComplexGeometry.SmoothEffectiveConnectionLifting

universe u v

section Germs

variable {D E M : Type u} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]

/-- Holomorphy in the chart of the image point. -/
def HolAt (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [ChartedSpace V M] (f : E → M) (x : E) : Prop :=
  ContinuousAt f x ∧ ContDiffAt ℂ ∞ ((chartAt V (f x)) ∘ f) x

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [ChartedSpace V M]

theorem preHol {b : D → E} {f : E → M} {x : D}
    (hb : ContDiffAt ℂ ∞ b x) (hf : HolAt V f (b x)) :
    HolAt V (f ∘ b) x := by
  have hb' : Tendsto b (𝓝 x) (𝓝 (b x)) := hb.continuousAt
  have hf' : Tendsto f (𝓝 (b x)) (𝓝 (f (b x))) := hf.1
  exact ⟨hf'.comp hb', hf.2.comp x hb⟩

theorem holCongr {f k : E → M} {x : E} (hf : HolAt V f x)
    (h : k =ᶠ[𝓝 x] f) : HolAt V k x := by
  constructor
  · change Tendsto k (𝓝 x) (𝓝 (k x))
    rw [h.eq_of_nhds]
    have ht : Tendsto f (𝓝 x) (𝓝 (f x)) := hf.1
    exact ht.congr' h.symm
  · change ContDiffAt ℂ ∞ ((chartAt V (k x)) ∘ k) x
    rw [h.eq_of_nhds]
    apply hf.2.congr_of_eventuallyEq
    filter_upwards [h] with y hy
    exact congrArg (fun a => chartAt V (f x) a) hy

theorem constHol (a : M) (x : E) : HolAt V (fun _ : E => a) x := by
  refine ⟨continuousAt_const, ?_⟩
  change ContDiffAt ℂ ∞ (fun _ : E => chartAt V a a) x
  exact contDiffAt_const

theorem symmHol (a : M) : HolAt V (chartAt V a).symm (chartAt V a a) := by
  let c := chartAt V a
  have hs : a ∈ c.source := mem_chart_source V a
  have ht := c.map_source hs
  refine ⟨c.symm.continuousAt ht, ?_⟩
  change ContDiffAt ℂ ∞ ((chartAt V (c.symm (c a))) ∘ c.symm) (c a)
  rw [c.left_inv hs]
  have hi : ContDiffAt ℂ ∞ (fun z : V => z) (c a) := contDiff_id.contDiffAt
  apply hi.congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds ht] with z hz
  exact c.right_inv hz

theorem staysInChart {f : E → M} {x : E} (hf : ContinuousAt f x) :
    ∀ᶠ y in 𝓝 x, f y ∈ (chartAt V (f x)).source :=
  hf ((chartAt V (f x)).open_source.mem_nhds (mem_chart_source V (f x)))

theorem backInOpen (a : M) {O : Set M} (ho : IsOpen O) (ha : a ∈ O) :
    ∀ᶠ y in 𝓝 (chartAt V a a), (chartAt V a).symm y ∈ O := by
  let c := chartAt V a
  have hs : a ∈ c.source := mem_chart_source V a
  exact (c.symm.continuousAt (c.map_source hs))
    (ho.mem_nhds (show c.symm (c a) ∈ O by rwa [c.left_inv hs]))

end Germs

/-- The complex Lie group conditions written in ordinary manifold charts. -/
structure LieCharts (V G : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ChartedSpace V G] : Prop where
  manifold : IsManifold 𝓘(ℂ,V) 1 G
  finite : FiniteDimensional ℂ V
  multiplication : ∀ a b : G, ContDiffAt ℂ ∞
    (fun z : V × V => chartAt V (a * b)
      ((chartAt V a).symm z.1 * (chartAt V b).symm z.2))
    (chartAt V a a, chartAt V b b)
  inversion : ∀ a : G, ContDiffAt ℂ ∞
    (fun z : V => chartAt V (a⁻¹) (((chartAt V a).symm z)⁻¹))
    (chartAt V a a)

abbrev unitChart (V G : Type u) [TopologicalSpace V] [Group G]
    [TopologicalSpace G] [ChartedSpace V G] := chartAt V (1 : G)

abbrev origin (V G : Type u) [TopologicalSpace V] [Group G]
    [TopologicalSpace G] [ChartedSpace V G] := unitChart V G 1

theorem unitChart_inv {V G : Type u} [TopologicalSpace V] [Group G]
    [TopologicalSpace G] [ChartedSpace V G] :
    (unitChart V G).symm (origin V G) = 1 :=
  (unitChart V G).left_inv (mem_chart_source V (1 : G))

section GroupGerms

variable {E V G : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace V G]

theorem holMul (K : LieCharts V G) {f g : E → G} {x : E}
    (hf : HolAt V f x) (hg : HolAt V g x) :
    HolAt V (fun y => f y * g y) x := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  have hfg : ContDiffAt ℂ ∞
      (fun y => (chartAt V (f x) (f y),chartAt V (g x) (g y))) x :=
    hf.2.prodMk hg.2
  have h := (K.multiplication (f x) (g x)).comp x hfg
  apply h.congr_of_eventuallyEq
  filter_upwards [staysInChart (V := V) hf.1, staysInChart (V := V) hg.1]
    with y hy hz
  change chartAt V (f x * g x) (f y * g y) =
    chartAt V (f x * g x)
      ((chartAt V (f x)).symm (chartAt V (f x) (f y)) *
        (chartAt V (g x)).symm (chartAt V (g x) (g y)))
  rw [(chartAt V (f x)).left_inv hy, (chartAt V (g x)).left_inv hz]

theorem holInv (K : LieCharts V G) {f : E → G} {x : E}
    (hf : HolAt V f x) : HolAt V (fun y => (f y)⁻¹) x := by
  refine ⟨hf.1.inv, ?_⟩
  have df : ContDiffAt ℂ ∞ (fun y => chartAt V (f x) (f y)) x := hf.2
  have h := (K.inversion (f x)).comp x df
  apply h.congr_of_eventuallyEq
  filter_upwards [staysInChart (V := V) hf.1] with y hy
  change chartAt V ((f x)⁻¹) ((f y)⁻¹) =
    chartAt V ((f x)⁻¹) (((chartAt V (f x)).symm (chartAt V (f x) (f y)))⁻¹)
  rw [(chartAt V (f x)).left_inv hy]

theorem atUnit {f : E → G} {x : E} (hf : HolAt V f x) (he : f x = 1) :
    ContDiffAt ℂ ∞ (fun y => unitChart V G (f y)) x := by
  have h := hf.2
  rw [he] at h
  exact h

end GroupGerms

section JetDefinitions

variable (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E G : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Group G] [TopologicalSpace G] [ChartedSpace V G]

/-- The moving-frame calculation before differentiation. -/
def groupExpression (g : E → G) (x : E) (z : E × V) : G :=
  (g x)⁻¹ * (unitChart V G).symm z.2 * g z.1

def chartExpression (g : E → G) (x : E) (z : E × V) : V :=
  unitChart V G (groupExpression V g x z)

/-- The derivative transports a base velocity and a Lie algebra coefficient. -/
def jet (g : E → G) (x : E) : E × V →L[ℂ] V :=
  fderiv ℂ (chartExpression V g x) (x, origin V G)

/-- Adjoint action with the right-principal-bundle convention. -/
def adj (a : G) : V →L[ℂ] V :=
  fderiv ℂ (fun z : V => unitChart V G
    (a⁻¹ * (unitChart V G).symm z * a)) (origin V G)

/-- The left logarithmic derivative g⁻¹dg. -/
def logarithmic (g : E → G) (x : E) : E →L[ℂ] V :=
  fderiv ℂ (fun y => unitChart V G ((g x)⁻¹ * g y)) x

end JetDefinitions

section Jets

variable {E V G : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace V G]

theorem insertRight (x : E) (y : V) :
    HasFDerivAt (fun t : V => (x,t))
      ((0 : V →L[ℂ] E).prod (ContinuousLinearMap.id ℂ V)) y := by
  have h : HasFDerivAt (fun _ : V => x) (0 : V →L[ℂ] E) y := by
    apply hasFDerivAt_const
  exact h.prodMk (ContinuousLinearMap.id ℂ V).hasFDerivAt

theorem insertLeft (x : E) (y : V) :
    HasFDerivAt (fun t : E => (t,y))
      ((ContinuousLinearMap.id ℂ E).prod (0 : E →L[ℂ] V)) x := by
  have h : HasFDerivAt (fun _ : E => y) (0 : E →L[ℂ] V) x := by
    apply hasFDerivAt_const
  exact (ContinuousLinearMap.id ℂ E).hasFDerivAt.prodMk h

theorem expression_center (g : E → G) (x : E) :
    groupExpression V g x (x,origin V G) = 1 := by
  change (g x)⁻¹ * (unitChart V G).symm (origin V G) * g x = 1
  rw [unitChart_inv, mul_one, inv_mul_cancel]

theorem chartExpression_center (g : E → G) (x : E) :
    chartExpression V g x (x,origin V G) = origin V G := by
  unfold chartExpression
  rw [expression_center]

theorem expression_hol (K : LieCharts V G) {g : E → G} {x : E}
    (hg : HolAt V g x) :
    HolAt V (groupExpression V g x) (x,origin V G) := by
  have h₁ := constHol (V := V) ((g x)⁻¹) (x,origin V G)
  have h₂ : HolAt V (fun z : E × V => (unitChart V G).symm z.2)
      (x,origin V G) :=
    preHol (b := fun z : E × V => z.2) (f := (unitChart V G).symm)
      (x := (x,origin V G)) contDiff_snd.contDiffAt (symmHol (V := V) (1 : G))
  have h₃ : HolAt V (fun z : E × V => g z.1) (x,origin V G) :=
    preHol (b := fun z : E × V => z.1) (f := g) (x := (x,origin V G))
      contDiff_fst.contDiffAt hg
  exact holMul K (holMul K h₁ h₂) h₃

theorem expression_diff (K : LieCharts V G) {g : E → G} {x : E}
    (hg : HolAt V g x) :
    DifferentiableAt ℂ (chartExpression V g x) (x,origin V G) :=
  (atUnit (expression_hol K hg) (expression_center g x)).differentiableAt (by simp)

theorem expression_mem (K : LieCharts V G) {g : E → G} {x : E}
    (hg : HolAt V g x) :
    ∀ᶠ z in 𝓝 (x,origin V G), groupExpression V g x z ∈ (unitChart V G).source := by
  apply (expression_hol K hg).1
  apply (unitChart V G).open_source.mem_nhds
  rw [expression_center]
  exact mem_chart_source V (1 : G)

theorem jet_vertical (K : LieCharts V G) {g : E → G} {x : E}
    (hg : HolAt V g x) (a : V) : jet V g x (0,a) = adj V (g x) a := by
  have h := ((expression_diff K hg).hasFDerivAt.comp (origin V G)
    (insertRight x (origin V G))).fderiv
  exact (congrArg (fun L : V →L[ℂ] V => L a) h).symm

theorem jet_base (K : LieCharts V G) {g : E → G} {x : E}
    (hg : HolAt V g x) (v : E) : jet V g x (v,0) = logarithmic V g x v := by
  have h := ((expression_diff K hg).hasFDerivAt.comp x
    (insertLeft x (origin V G))).fderiv
  have e : chartExpression V g x ∘ (fun y : E => (y,origin V G)) =
      (fun y => unitChart V G ((g x)⁻¹ * g y)) := by
    funext y
    change unitChart V G ((g x)⁻¹ * (unitChart V G).symm (origin V G) * g y) = _
    rw [unitChart_inv, mul_one]
  rw [e] at h
  exact (congrArg (fun L : E →L[ℂ] V => L v) h).symm

theorem jet_formula (K : LieCharts V G) {g : E → G} {x : E}
    (hg : HolAt V g x) (v : E) (a : V) :
    jet V g x (v,a) = adj V (g x) a + logarithmic V g x v := by
  have e : ((v,a) : E × V) = (0,a) + (v,0) := by
    apply Prod.ext <;> simp
  rw [e, map_add, jet_vertical K hg, jet_base K hg]

theorem adj_one (a : V) : adj V (1 : G) a = a := by
  have e : (fun t : V => unitChart V G
      ((1 : G)⁻¹ * (unitChart V G).symm t * 1)) =ᶠ[𝓝 (origin V G)]
      (fun t => t) := by
    have ht := (unitChart V G).map_source (mem_chart_source V (1 : G))
    filter_upwards [(unitChart V G).open_target.mem_nhds ht] with y hy
    rw [inv_one, one_mul, mul_one, (unitChart V G).right_inv hy]
  have hi : HasFDerivAt (fun t : V => t) (ContinuousLinearMap.id ℂ V)
      (origin V G) := (ContinuousLinearMap.id ℂ V).hasFDerivAt
  unfold adj
  rw [e.fderiv_eq, hi.fderiv]
  rfl

/-- Functoriality of change of section, including the inhomogeneous term. -/
theorem jet_mul (K : LieCharts V G) {g h k : E → G} {x : E}
    (hg : HolAt V g x) (hh : HolAt V h x)
    (he : ∀ᶠ y in 𝓝 x, k y = g y * h y) (v : E) (a : V) :
    jet V k x (v,a) = jet V h x (v,jet V g x (v,a)) := by
  let z := (x,origin V G)
  let m := fun t : E × V => (t.1,chartExpression V g x t)
  have hm : m z = z := Prod.ext rfl (chartExpression_center g x)
  have dm : HasFDerivAt m ((ContinuousLinearMap.fst ℂ E V).prod (jet V g x)) z :=
    (ContinuousLinearMap.fst ℂ E V).hasFDerivAt.prodMk
      (expression_diff K hg).hasFDerivAt
  have dh : DifferentiableAt ℂ (chartExpression V h x) (m z) := by
    rw [hm]
    exact expression_diff K hh
  have d := (dh.hasFDerivAt.comp z dm).fderiv
  rw [hm] at d
  have hk : ∀ᶠ t in 𝓝 z, k t.1 = g t.1 * h t.1 :=
    (show ContinuousAt (fun t : E × V => t.1) z from continuous_fst.continuousAt) he
  have e : chartExpression V k x =ᶠ[𝓝 z] chartExpression V h x ∘ m := by
    filter_upwards [expression_mem K hg, hk] with t ht ht'
    change unitChart V G ((k x)⁻¹ * (unitChart V G).symm t.2 * k t.1) =
      unitChart V G ((h x)⁻¹ * (unitChart V G).symm
        (unitChart V G (groupExpression V g x t)) * h t.1)
    rw [(unitChart V G).left_inv ht, he.self_of_nhds, ht']
    simp only [groupExpression, mul_inv_rev, mul_assoc]
  change fderiv ℂ (chartExpression V k x) z (v,a) = _
  rw [e.fderiv_eq, d]
  rfl

theorem adj_mul (K : LieCharts V G) (g h : G) (a : V) :
    adj V (g * h) a = adj V h (adj V g a) := by
  have hg := constHol (V := V) g (0 : V)
  have hh := constHol (V := V) h (0 : V)
  have hk := constHol (V := V) (g * h) (0 : V)
  have d := jet_mul K hg hh (k := fun _ : V => g * h)
    (Eventually.of_forall fun _ => rfl) (0 : V) a
  rw [jet_vertical K hk, jet_vertical K hg, jet_vertical K hh] at d
  exact d

theorem jet_reparam (K : LieCharts V G) {g k : E → G} {t : E → E} {x : E}
    (ht : DifferentiableAt ℂ t x) (hg : HolAt V g (t x))
    (he : k =ᶠ[𝓝 x] g ∘ t) (v : E) (a : V) :
    jet V k x (v,a) = jet V g (t x) (fderiv ℂ t x v,a) := by
  let z := (x,origin V G)
  let m := fun y : E × V => (t y.1,y.2)
  have dm : HasFDerivAt m
      (((fderiv ℂ t x).comp (ContinuousLinearMap.fst ℂ E V)).prod
        (ContinuousLinearMap.snd ℂ E V)) z :=
    (ht.hasFDerivAt.comp z (ContinuousLinearMap.fst ℂ E V).hasFDerivAt).prodMk
      (ContinuousLinearMap.snd ℂ E V).hasFDerivAt
  have d := ((expression_diff K hg).hasFDerivAt.comp z dm).fderiv
  have hh : ∀ᶠ y in 𝓝 z, k y.1 = g (t y.1) :=
    (show ContinuousAt (fun y : E × V => y.1) z from continuous_fst.continuousAt) he
  have e : chartExpression V k x =ᶠ[𝓝 z] chartExpression V g (t x) ∘ m := by
    filter_upwards [hh] with y hy
    change unitChart V G ((k x)⁻¹ * (unitChart V G).symm y.2 * k y.1) =
      unitChart V G ((g (t x))⁻¹ * (unitChart V G).symm y.2 * g (t y.1))
    rw [he.eq_of_nhds, hy]
    rfl
  change fderiv ℂ (chartExpression V k x) z (v,a) = _
  rw [e.fderiv_eq, d]
  rfl

/-- Joint holomorphy before taking the derivative in the last two variables. -/
theorem joint_hol (K : LieCharts V G) {g : E → G} {x : E}
    (hg : HolAt V g x) : ContDiffAt ℂ ∞
      (fun z : E × E × V => chartExpression V g z.1 z.2) (x,x,origin V G) := by
  let z := (x,x,origin V G)
  have h₁ : ContDiffAt ℂ ∞ (fun p : E × E × V => p.1) z :=
    contDiff_fst.contDiffAt
  have h₂ : ContDiffAt ℂ ∞ (fun p : E × E × V => p.2.1) z :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have h₃ : ContDiffAt ℂ ∞ (fun p : E × E × V => p.2.2) z :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have a := holInv K (preHol (f := g) h₁ hg)
  have b := preHol (f := (unitChart V G).symm) h₃ (symmHol (V := V) (1 : G))
  have c := preHol (f := g) h₂ hg
  exact atUnit (holMul K (holMul K a b) c) (expression_center (V := V) g x)

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

theorem smoothJet (K : LieCharts V G) {g : E → G} {x : E}
    (hg : ∀ᶠ y in 𝓝 x, HolAt V g y) (v : E) {a : E → V}
    (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (fun y => jet V g y (v,a y)) x := by
  let F := fun z : E × E × V => chartExpression V g z.1 z.2
  let s := fun p : E × V => (p.1,p.1,origin V G)
  let t := fun p : E × V => ((0 : E),v,p.2)
  have hs : ContDiffAt ℂ ∞ s (x,a x) :=
    contDiff_fst.contDiffAt.prodMk (contDiff_fst.contDiffAt.prodMk contDiffAt_const)
  have ht : ContDiffAt ℂ ∞ t (x,a x) :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiff_snd.contDiffAt)
  have hd : ContDiffAt ℂ ∞ (fderiv ℂ F) (s (x,a x)) :=
    (joint_hol K hg.self_of_nhds).fderiv_right (m := ∞) (by simp)
  have hc : ContDiffAt ℂ ∞ (fun p : E × V => fderiv ℂ F (s p) (t p)) (x,a x) :=
    (hd.comp (x,a x) hs).clm_apply ht
  have hr : ContDiffAt ℝ ∞ (fun p : E × V => fderiv ℂ F (s p) (t p)) (x,a x) :=
    hc.restrict_scalars ℝ
  have hp : ContDiffAt ℝ ∞ (fun y : E => (y,a y)) x := contDiff_id.contDiffAt.prodMk ha
  apply (hr.comp x hp).congr_of_eventuallyEq
  filter_upwards [hg] with y hy
  have d := (((joint_hol K hy).differentiableAt (by simp)).hasFDerivAt.comp
    (y,origin V G) (insertRight y (y,origin V G))).fderiv
  exact congrArg (fun L : (E × V) →L[ℂ] V => L (v,a y)) d

end Jets

section HomDefinitions

variable (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  {G H : Type u} [Group G] [TopologicalSpace G] [ChartedSpace V G]
  [Group H] [TopologicalSpace H] [ChartedSpace W H]

def homChart (q : G →* H) (a : V) : W :=
  unitChart W H (q ((unitChart V G).symm a))

/-- The actual differential at the identity, in tangent-model coordinates. -/
def dHom (q : G →* H) : V →L[ℂ] W := fderiv ℂ (homChart V W q) (origin V G)

end HomDefinitions

section HomCalculus

variable {E V W G H : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace V G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [ChartedSpace W H]
  {q : G →* H}

theorem homChart_diff (hq : HolAt W (q ∘ (unitChart V G).symm) (origin V G)) :
    DifferentiableAt ℂ (homChart V W q) (origin V G) := by
  have he : (q ∘ (unitChart V G).symm) (origin V G) = 1 := by
    rw [Function.comp_apply, unitChart_inv, map_one]
  exact (atUnit hq he).differentiableAt (by simp)

/-- Naturality of the whole principal connection transformation formula. -/
theorem jet_map (K : LieCharts V G) (J : LieCharts W H)
    (hq : HolAt W (q ∘ (unitChart V G).symm) (origin V G))
    {g : E → G} {k : E → H} {x : E} (hg : HolAt V g x) (hk : HolAt W k x)
    (he : ∀ᶠ y in 𝓝 x, k y = q (g y)) (v : E) (a : V) :
    dHom V W q (jet V g x (v,a)) = jet W k x (v,dHom V W q a) := by
  let z := (x,origin V G)
  let m := fun t : E × V => (t.1,homChart V W q t.2)
  have hm : m z = (x,origin W H) := by
    change (x,unitChart W H (q ((unitChart V G).symm (origin V G)))) = _
    rw [unitChart_inv, map_one] <;> rfl
  have d₀ : DifferentiableAt ℂ (homChart V W q) (origin V G) :=
    homChart_diff hq
  have ds : HasFDerivAt (fun t : E × V => t.2)
      (ContinuousLinearMap.snd ℂ E V) z :=
    (ContinuousLinearMap.snd ℂ E V).hasFDerivAt
  have dq : HasFDerivAt (homChart V W q) (dHom V W q) z.2 :=
    d₀.hasFDerivAt
  have d₂ := dq.comp z ds
  have dm : HasFDerivAt m ((ContinuousLinearMap.fst ℂ E V).prod
      ((dHom V W q).comp (ContinuousLinearMap.snd ℂ E V))) z :=
    (ContinuousLinearMap.fst ℂ E V).hasFDerivAt.prodMk d₂
  have hz : chartExpression V g x z = origin V G := chartExpression_center g x
  have hl : DifferentiableAt ℂ (homChart V W q) (chartExpression V g x z) := by
    rw [hz]
    exact d₀
  have hr : DifferentiableAt ℂ (chartExpression W k x) (m z) := by
    rw [hm]
    exact expression_diff J hk
  have dl := (hl.hasFDerivAt.comp z (expression_diff K hg).hasFDerivAt).fderiv
  have dr := (hr.hasFDerivAt.comp z dm).fderiv
  rw [hz] at dl
  rw [hm] at dr
  have hu₀ : ∀ᶠ u in 𝓝 (origin V G),
      q ((unitChart V G).symm u) ∈ (unitChart W H).source := by
    have hbase : (q ∘ (unitChart V G).symm) (origin V G) ∈
        (unitChart W H).source := by
      rw [Function.comp_apply, unitChart_inv, map_one]
      exact mem_chart_source W (1 : H)
    exact hq.1 ((unitChart W H).open_source.mem_nhds hbase)
  have hu : ∀ᶠ t in 𝓝 z, q ((unitChart V G).symm t.2) ∈ (unitChart W H).source :=
    (show ContinuousAt (fun t : E × V => t.2) z from continuous_snd.continuousAt) hu₀
  have he' : ∀ᶠ t in 𝓝 z, k t.1 = q (g t.1) :=
    (show ContinuousAt (fun t : E × V => t.1) z from continuous_fst.continuousAt) he
  have e : homChart V W q ∘ chartExpression V g x =ᶠ[𝓝 z]
      chartExpression W k x ∘ m := by
    filter_upwards [expression_mem K hg, hu, he'] with t ht ht' ht''
    change unitChart W H (q ((unitChart V G).symm
      (unitChart V G (groupExpression V g x t)))) =
      unitChart W H ((k x)⁻¹ * (unitChart W H).symm
        (unitChart W H (q ((unitChart V G).symm t.2))) * k t.1)
    rw [(unitChart V G).left_inv ht, (unitChart W H).left_inv ht',
      he.self_of_nhds, ht'']
    simp only [groupExpression, map_mul, map_inv]
  rw [e.fderiv_eq, dr] at dl
  exact (congrArg (fun L : (E × V) →L[ℂ] W => L (v,a)) dl).symm

/-- Differentiate the identity slice of the quotient chart to obtain a
complex-linear section of the quotient differential. -/
theorem split_dHom (hq : HolAt W (q ∘ (unitChart V G).symm) (origin V G))
    (c : W → G) (hc : c (origin W H) = 1) (hs : HolAt V c (origin W H))
    (hp : ∀ᶠ w in 𝓝 (origin W H), q (c w) = (unitChart W H).symm w) :
    ∃ σ : W →L[ℂ] V, ∀ w, dHom V W q (σ w) = w := by
  let l := fun w => unitChart V G (c w)
  have h₀ : l (origin W H) = origin V G :=
    congrArg (fun g => unitChart V G g) hc
  have dl : DifferentiableAt ℂ l (origin W H) :=
    (atUnit hs hc).differentiableAt (by simp)
  have hq' : DifferentiableAt ℂ (homChart V W q) (l (origin W H)) := by
    rw [h₀]
    exact homChart_diff hq
  have d := (hq'.hasFDerivAt.comp (origin W H) dl.hasFDerivAt).fderiv
  rw [h₀] at d
  have hm : ∀ᶠ w in 𝓝 (origin W H), c w ∈ (unitChart V G).source := by
    apply hs.1
    apply (unitChart V G).open_source.mem_nhds
    rw [hc]
    exact mem_chart_source V (1 : G)
  have ht := (unitChart W H).map_source (mem_chart_source W (1 : H))
  have e : homChart V W q ∘ l =ᶠ[𝓝 (origin W H)] (fun w => w) := by
    filter_upwards [hm, hp, (unitChart W H).open_target.mem_nhds ht] with w hw hw' hw''
    change unitChart W H (q ((unitChart V G).symm (unitChart V G (c w)))) = w
    rw [(unitChart V G).left_inv hw, hw', (unitChart W H).right_inv hw'']
  have hid : HasFDerivAt (fun w : W => w) (ContinuousLinearMap.id ℂ W)
      (origin W H) := (ContinuousLinearMap.id ℂ W).hasFDerivAt
  rw [e.fderiv_eq, hid.fderiv] at d
  refine ⟨fderiv ℂ l (origin W H), ?_⟩
  intro w
  exact (congrArg (fun L : W →L[ℂ] W => L w) d).symm

end HomCalculus

end NzLean.ComplexGeometry.SmoothEffectiveConnectionLifting
end
