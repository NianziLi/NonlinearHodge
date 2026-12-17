import ComplexFiberBundle.Geometry.KahlerFibrations.RelativeSymplecticConnection
import ComplexFiberBundle.Geometry.Energy.TangentSymplecticConnection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Li–Sheng, arXiv 2602.13838v3, Lemma 4.8 (lem:verti_closed),
source line 1554, citing McDuff–Salamon, Lemma 6.3.5.

We choose adapted real charts of the smooth bundle. Tangent vectors
at each point are expressed in its chartAt frame, as in the definition
of TangentSpace. Changes of frame are derivatives of chart changes.

The exterior differential is given by the Koszul formula. The relative
Lie derivative differentiates the restricted pairing and uses the
brackets of lifted and vertical fields. We prove that these brackets
are vertical and identify both operations in product coordinates.
The imported horizontalLift_preserves_iff supplies the local criterion.

This is the preservation criterion of Lemma 4.8. The parent
reconstruction in Theorems 1.16 and 6.32 still requires the geometric
family, moduli spaces and nonabelian Hodge comparison.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open Filter
open VectorField (lieBracket)
open scoped Topology Manifold
open NonlinearHodge.PaperGeometry.RelativeSymplectic

namespace NzLean.RelativelyKahlerFibrations.VerticalClosure48

private theorem diff_of_germ {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {p : E} (e : f =ᶠ[𝓝 p] g)
    (hg : DifferentiableAt ℝ g p) : DifferentiableAt ℝ f p :=
  (hg.hasFDerivAt.congr_of_eventuallyEq e).differentiableAt

/-- Chain rule for a parametrization followed by a fixed linear
restriction. We keep the intermediate derivative and its base point
explicit, including when the intermediate space consists of forms. -/
private theorem fderiv_linear_after_comp
    {D : Type*} {E : Type*} {F : Type*} {G : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : D → E) (f : E → F) (L : F →L[ℝ] G) (p u : D)
    (hg : DifferentiableAt ℝ g p) (hf : DifferentiableAt ℝ f (g p)) :
    fderiv ℝ (fun t => L (f (g t))) p u =
      L (fderiv ℝ f (g p) (fderiv ℝ g p u)) := by
  have hfg := hf.hasFDerivAt.comp p hg.hasFDerivAt
  have hL : HasFDerivAt (fun z : F => L z) L ((f ∘ g) p) :=
    L.hasFDerivAt
  have e := (hL.comp p hfg).fderiv
  exact congrArg (fun T : D →L[ℝ] G => T u) e

section Charts

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

def transition {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (i j : M) (q : E) : E :=
  chartAt E j ((chartAt E i).symm q)

/-- Only two derivatives of the changes of smooth coordinates are needed. -/
def RegularCharts (M : Type*) [TopologicalSpace M] [ChartedSpace E M] : Prop :=
  ∀ i j y : M, y ∈ (chartAt E i).source → y ∈ (chartAt E j).source →
    ContDiffAt ℝ 2 (transition E i j) (chartAt E i y)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

def chartD (i j y : M) : E →L[ℝ] E :=
  fderiv ℝ (transition E i j) (chartAt E i y)

omit [NormedSpace ℝ E] in
theorem chart_germ (i y : M) (hy : y ∈ (chartAt E i).source) :
    ∀ᶠ q in 𝓝 (chartAt E i y),
      (chartAt E i).symm q ∈ (chartAt E i).source ∧
      chartAt E i ((chartAt E i).symm q) = q := by
  filter_upwards [(chartAt E i).open_target.mem_nhds
    ((chartAt E i).map_source hy)] with q hq
  exact ⟨(chartAt E i).map_target hq, (chartAt E i).right_inv hq⟩

omit [NormedSpace ℝ E] in
theorem overlap_germ (i j y : M) (hi : y ∈ (chartAt E i).source)
    (hj : y ∈ (chartAt E j).source) :
    ∀ᶠ q in 𝓝 (chartAt E i y), (chartAt E i).symm q ∈ (chartAt E j).source := by
  have hc : ContinuousAt (chartAt E i).symm (chartAt E i y) :=
    (chartAt E i).symm.continuousAt ((chartAt E i).map_source hi)
  have h : ∀ᶠ z in 𝓝 ((chartAt E i).symm (chartAt E i y)),
      z ∈ (chartAt E j).source := by
    rw [(chartAt E i).left_inv hi]
    exact (chartAt E j).open_source.mem_nhds hj
  exact hc.tendsto.eventually h

theorem transition_diff (R : RegularCharts E M) (i j y : M)
    (hi : y ∈ (chartAt E i).source) (hj : y ∈ (chartAt E j).source) :
    DifferentiableAt ℝ (transition E i j) (chartAt E i y) :=
  (R i j y hi hj).differentiableAt (by norm_num)

theorem chartD_self (i y : M) (hi : y ∈ (chartAt E i).source) (v : E) :
    chartD E i i y v = v := by
  have g : transition E i i =ᶠ[𝓝 (chartAt E i y)]
      (fun q => (ContinuousLinearMap.id ℝ E) q) := by
    filter_upwards [chart_germ E i y hi] with q hq
    exact hq.2
  have e : chartD E i i y = ContinuousLinearMap.id ℝ E :=
    g.fderiv_eq.trans (ContinuousLinearMap.id ℝ E).hasFDerivAt.fderiv
  exact congrArg (fun L : E →L[ℝ] E => L v) e

theorem chartD_comp (R : RegularCharts E M) (i j k y : M)
    (hi : y ∈ (chartAt E i).source) (hj : y ∈ (chartAt E j).source)
    (hk : y ∈ (chartAt E k).source) (v : E) :
    chartD E j k y (chartD E i j y v) = chartD E i k y v := by
  have a := transition_diff E R i j y hi hj
  have center : transition E i j (chartAt E i y) = chartAt E j y := by
    unfold transition
    rw [(chartAt E i).left_inv hi]
  have b : DifferentiableAt ℝ (transition E j k)
      (transition E i j (chartAt E i y)) := by
    rw [center]
    exact transition_diff E R j k y hj hk
  have g : (transition E j k ∘ transition E i j) =ᶠ[𝓝 (chartAt E i y)]
      transition E i k := by
    filter_upwards [overlap_germ E i j y hi hj] with q hq
    simp only [Function.comp_apply, transition, (chartAt E j).left_inv hq]
  have e := (b.hasFDerivAt.comp (chartAt E i y) a.hasFDerivAt).fderiv.symm.trans
    g.fderiv_eq
  rw [center] at e
  exact congrArg (fun L : E →L[ℝ] E => L v) e

theorem chartD_inv (R : RegularCharts E M) (i j y : M)
    (hi : y ∈ (chartAt E i).source) (hj : y ∈ (chartAt E j).source) (v : E) :
    chartD E j i y (chartD E i j y v) = v :=
  (chartD_comp E R i j i y hi hj hi v).trans (chartD_self E i y hi v)

/-- Components of a tangent field in the chart centered at i. -/
def vectorIn (i : M) (H : M → E) (q : E) : E :=
  let y := (chartAt E i).symm q
  chartD E y i y (H y)

/-- A field given in one chart, extended arbitrarily outside its source. -/
def vectorOf (i : M) (H : E → E) (y : M) : E :=
  chartD E i y y (H (chartAt E i y))

theorem vector_center (i : M) (H : M → E) :
    vectorIn E i H (chartAt E i i) = H i := by
  unfold vectorIn
  rw [(chartAt E i).left_inv (mem_chart_source E i)]
  exact chartD_self E i i (mem_chart_source E i) (H i)

theorem vector_recover (R : RegularCharts E M) (i : M) (H : E → E) :
    vectorIn E i (vectorOf E i H) =ᶠ[𝓝 (chartAt E i i)] H := by
  filter_upwards [chart_germ E i i (mem_chart_source E i)] with q hq
  let y := (chartAt E i).symm q
  have he : chartAt E i y = q := hq.2
  change chartD E y i y (chartD E i y y (H (chartAt E i y))) = H q
  rw [chartD_inv E R i y y hq.1 (mem_chart_source E y), he]

/-- The off-source value makes the coordinate representative total.
No assertion of differentiability is made at the boundary of a chart. -/
def frame (i y : M) : E →L[ℝ] E := by
  classical
  exact if y ∈ (chartAt E i).source then chartD E i y y
    else ContinuousLinearMap.id ℝ E

theorem frame_eq (i y : M) (h : y ∈ (chartAt E i).source) :
    frame E i y = chartD E i y y := by
  classical
  simp [frame, h]

/-- Pullback of a pointwise bilinear form to a coordinate chart. -/
def formIn (ω : M → Form E) (i : M) (q : E) : Form E :=
  let y := (chartAt E i).symm q
  let T := frame E i y
  (((ω y).comp T).flip.comp T).flip

theorem formIn_eval (ω : M → Form E) (i : M) (q a b : E) :
    formIn E ω i q a b =
      ω ((chartAt E i).symm q) (frame E i ((chartAt E i).symm q) a)
        (frame E i ((chartAt E i).symm q) b) := rfl

theorem form_center (ω : M → Form E) (x : M) (a b : E) :
    formIn E ω x (chartAt E x x) a b = ω x a b := by
  simp only [formIn_eval, (chartAt E x).left_inv (mem_chart_source E x),
    frame_eq E x x (mem_chart_source E x), chartD_self E x x (mem_chart_source E x)]

theorem form_skew (ω : M → Form E)
    (sk : ∀ y a b, ω y a b = -ω y b a) (i : M) (q a b : E) :
    formIn E ω i q a b = -formIn E ω i q b a := by
  simp only [formIn_eval]
  exact sk _ _ _

theorem form_overlap (R : RegularCharts E M) (ω : M → Form E)
    (i j y : M) (hi : y ∈ (chartAt E i).source)
    (hj : y ∈ (chartAt E j).source) (a b : E) :
    formIn E ω i (chartAt E i y) a b =
      formIn E ω j (chartAt E j y) (chartD E i j y a) (chartD E i j y b) := by
  simp only [formIn_eval, (chartAt E i).left_inv hi, (chartAt E j).left_inv hj,
    frame_eq E i y hi, frame_eq E j y hj,
    chartD_comp E R i j y y hi hj (mem_chart_source E y)]

theorem pair_germ (R : RegularCharts E M) (ω : M → Form E)
    (i : M) (U W : M → E) :
    (fun q => ω ((chartAt E i).symm q) (U ((chartAt E i).symm q))
      (W ((chartAt E i).symm q))) =ᶠ[𝓝 (chartAt E i i)]
    (fun q => formIn E ω i q (vectorIn E i U q) (vectorIn E i W q)) := by
  filter_upwards [chart_germ E i i (mem_chart_source E i)] with q hq
  let y := (chartAt E i).symm q
  change ω y (U y) (W y) =
    ω y (frame E i y (chartD E y i y (U y)))
      (frame E i y (chartD E y i y (W y)))
  rw [frame_eq E i y hq.1]
  simp only [chartD_inv E R y i y (mem_chart_source E y) hq.1]

/-- Directional differentiation of a scalar function on the manifold. -/
def along (H : M → E) (f : M → ℝ) (x : M) : ℝ :=
  fderiv ℝ (fun q => f ((chartAt E x).symm q)) (chartAt E x x) (H x)

/-- The commutator in the tangent frame at its evaluation point. -/
def bracketAt (H U : M → E) (x : M) : E :=
  lieBracket ℝ (vectorIn E x H) (vectorIn E x U) (chartAt E x x)

def lieAt (ω : M → Form E) (H U W : M → E) (x : M) : ℝ :=
  along E H (fun y => ω y (U y) (W y)) x -
    ω x (bracketAt E H U x) (W x) - ω x (U x) (bracketAt E H W x)

theorem lieAt_chart (R : RegularCharts E M) (ω : M → Form E)
    (H U W : M → E) (x : M) :
    lieAt E ω H U W x = lieDerivative (formIn E ω x)
      (vectorIn E x H) (vectorIn E x U) (vectorIn E x W) (chartAt E x x) := by
  unfold lieAt along bracketAt lieDerivative
  rw [(pair_germ E R ω x U W).fderiv_eq]
  simp only [vector_center E, form_center E]

def cyclicTerm (ω : M → Form E) (H U W : M → E) (x : M) : ℝ :=
  along E H (fun y => ω y (U y) (W y)) x - ω x (bracketAt E H U x) (W x)

def koszul (ω : M → Form E) (H U W : M → E) (x : M) : ℝ :=
  cyclicTerm E ω H U W x + cyclicTerm E ω U W H x + cyclicTerm E ω W H U x

/-- Exterior differential on tangent vectors, initially using fixed
coordinate extensions. Extension independence is proved below. -/
def exteriorAt (ω : M → Form E) (x : M) (a b c : E) : ℝ :=
  koszul E ω (vectorOf E x (fun _ => a)) (vectorOf E x (fun _ => b))
    (vectorOf E x (fun _ => c)) x

private theorem cyclicTerm_chart (R : RegularCharts E M) (ω : M → Form E)
    (H U W : M → E) (x : M)
    (hω : DifferentiableAt ℝ (formIn E ω x) (chartAt E x x))
    (hU : DifferentiableAt ℝ (vectorIn E x U) (chartAt E x x))
    (hW : DifferentiableAt ℝ (vectorIn E x W) (chartAt E x x)) :
    cyclicTerm E ω H U W x =
      fderiv ℝ (formIn E ω x) (chartAt E x x) (H x) (U x) (W x) +
      ω x (fderiv ℝ (vectorIn E x H) (chartAt E x x) (U x)) (W x) +
      ω x (U x) (fderiv ℝ (vectorIn E x W) (chartAt E x x) (H x)) := by
  have e : cyclicTerm E ω H U W x =
      lieAt E ω H U W x + ω x (U x) (bracketAt E H W x) := by
    unfold cyclicTerm lieAt
    rw [sub_add_cancel]
  rw [e, lieAt_chart E R ω H U W x, lieDerivative_eq hω hU hW]
  unfold bracketAt lieBracket
  simp only [vector_center E, form_center E, map_sub]
  ring

theorem koszul_chart (R : RegularCharts E M) (ω : M → Form E)
    (H U W : M → E) (x : M)
    (hω : DifferentiableAt ℝ (formIn E ω x) (chartAt E x x))
    (sk : ∀ y a b, ω y a b = -ω y b a)
    (hH : DifferentiableAt ℝ (vectorIn E x H) (chartAt E x x))
    (hU : DifferentiableAt ℝ (vectorIn E x U) (chartAt E x x))
    (hW : DifferentiableAt ℝ (vectorIn E x W) (chartAt E x x)) :
    koszul E ω H U W x =
      exterior (formIn E ω x) (chartAt E x x) (H x) (U x) (W x) := by
  unfold koszul
  rw [cyclicTerm_chart E R ω H U W x hω hU hW,
    cyclicTerm_chart E R ω U W H x hω hW hH,
    cyclicTerm_chart E R ω W H U x hω hH hU]
  rw [sk x (fderiv ℝ (vectorIn E x H) (chartAt E x x) (U x)) (W x),
    sk x (fderiv ℝ (vectorIn E x U) (chartAt E x x) (W x)) (H x),
    sk x (fderiv ℝ (vectorIn E x W) (chartAt E x x) (H x)) (U x)]
  unfold exterior
  ring

theorem exteriorAt_chart (R : RegularCharts E M) (ω : M → Form E) (x : M)
    (hω : DifferentiableAt ℝ (formIn E ω x) (chartAt E x x))
    (sk : ∀ y a b, ω y a b = -ω y b a) (a b c : E) :
    exteriorAt E ω x a b c = exterior (formIn E ω x) (chartAt E x x) a b c := by
  have hd (v : E) : DifferentiableAt ℝ
      (vectorIn E x (vectorOf E x (fun _ => v))) (chartAt E x x) :=
    diff_of_germ (vector_recover E R x (fun _ => v)) (differentiableAt_const v)
  unfold exteriorAt
  rw [koszul_chart E R ω _ _ _ x hω sk (hd a) (hd b) (hd c)]
  simp only [vectorOf, chartD_self E x x (mem_chart_source E x)]

theorem exteriorAt_fields (R : RegularCharts E M) (ω : M → Form E)
    (H U W : M → E) (x : M)
    (hω : DifferentiableAt ℝ (formIn E ω x) (chartAt E x x))
    (sk : ∀ y a b, ω y a b = -ω y b a)
    (hH : DifferentiableAt ℝ (vectorIn E x H) (chartAt E x x))
    (hU : DifferentiableAt ℝ (vectorIn E x U) (chartAt E x x))
    (hW : DifferentiableAt ℝ (vectorIn E x W) (chartAt E x x)) :
    exteriorAt E ω x (H x) (U x) (W x) = koszul E ω H U W x := by
  rw [exteriorAt_chart E R ω x hω sk,
    koszul_chart E R ω H U W x hω sk hH hU hW]

end Charts

private theorem bracket_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H H' U U' : E → E} {p : E}
    (hH : H =ᶠ[𝓝 p] H') (hU : U =ᶠ[𝓝 p] U') :
    lieBracket ℝ H U p = lieBracket ℝ H' U' p := by
  unfold lieBracket
  rw [hH.fderiv_eq, hU.fderiv_eq, hH.self_of_nhds, hU.self_of_nhds]

private theorem lie_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω : E → Form E} {H H' U U' W W' : E → E} {p : E}
    (hH : H =ᶠ[𝓝 p] H') (hU : U =ᶠ[𝓝 p] U') (hW : W =ᶠ[𝓝 p] W') :
    lieDerivative ω H U W p = lieDerivative ω H' U' W' p := by
  have e : (fun q => ω q (U q) (W q)) =ᶠ[𝓝 p]
      (fun q => ω q (U' q) (W' q)) := by
    filter_upwards [hU, hW] with q hu hw
    rw [hu, hw]
  unfold lieDerivative
  rw [e.fderiv_eq, bracket_germ hH hU, bracket_germ hH hW,
    hH.self_of_nhds, hU.self_of_nhds, hW.self_of_nhds]

section BundleCharts

variable (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (B × V) X]
    {S : Type*} [TopologicalSpace S] [ChartedSpace B S]

/-- Adapted coordinates obtained from local bundle trivializations
and charts of the base and fiber. The base coordinate of each total
chart is the chosen base chart composed with the projection. -/
structure Adapted (π : X → S) : Prop where
  total : RegularCharts (B × V) X
  base : RegularCharts B S
  maps : ∀ i y : X, y ∈ (chartAt (B × V) i).source →
    π y ∈ (chartAt B (π i)).source
  over : ∀ i y : X, y ∈ (chartAt (B × V) i).source →
    (chartAt (B × V) i y).1 = chartAt B (π i) (π y)

/-- Differential of the bundle projection in the native tangent frames. -/
def projectionD (π : X → S) (x : X) : (B × V) →L[ℝ] B :=
  fderiv ℝ (fun q => chartAt B (π x) (π ((chartAt (B × V) x).symm q)))
    (chartAt (B × V) x x)

def verticalIn (i : X) (U : X → V) (q : B × V) : V :=
  (vectorIn (B × V) i (fun y => (0, U y)) q).2

end BundleCharts

section Bundles

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (B × V) X]
    {S : Type*} [TopologicalSpace S] [ChartedSpace B S]
    {π : X → S}

theorem projectionD_eq (A : Adapted B V π) (x : X) :
    projectionD B V π x = ContinuousLinearMap.fst ℝ B V := by
  have g : (fun q => chartAt B (π x) (π ((chartAt (B × V) x).symm q)))
      =ᶠ[𝓝 (chartAt (B × V) x x)] (fun q => (ContinuousLinearMap.fst ℝ B V) q) := by
    filter_upwards [chart_germ (B × V) x x (mem_chart_source (B × V) x)] with q hq
    exact (A.over x _ hq.1).symm.trans (congrArg Prod.fst hq.2)
  exact g.fderiv_eq.trans (ContinuousLinearMap.fst ℝ B V).hasFDerivAt.fderiv

/-- Every adapted change of frame induces the base change on its
quotient by the vertical vectors. -/
theorem chartD_fst (A : Adapted B V π) (i j y : X)
    (hi : y ∈ (chartAt (B × V) i).source) (hj : y ∈ (chartAt (B × V) j).source)
    (v : B × V) :
    (chartD (B × V) i j y v).1 = chartD B (π i) (π j) (π y) v.1 := by
  let F := ContinuousLinearMap.fst ℝ B V
  have g : (F ∘ transition (B × V) i j) =ᶠ[𝓝 (chartAt (B × V) i y)]
      (transition B (π i) (π j) ∘ F) := by
    filter_upwards [chart_germ (B × V) i y hi,
      overlap_germ (B × V) i j y hi hj] with q hq hjq
    let z := (chartAt (B × V) i).symm q
    have e : q.1 = chartAt B (π i) (π z) :=
      (congrArg Prod.fst hq.2).symm.trans (A.over i z hq.1)
    change (chartAt (B × V) j z).1 =
      chartAt B (π j) ((chartAt B (π i)).symm q.1)
    rw [A.over j z hjq, e, (chartAt B (π i)).left_inv (A.maps i z hq.1)]
  have a := transition_diff (B × V) A.total i j y hi hj
  have b : DifferentiableAt ℝ (transition B (π i) (π j))
      (F (chartAt (B × V) i y)) := by
    change DifferentiableAt ℝ (transition B (π i) (π j)) (chartAt (B × V) i y).1
    rw [A.over i y hi]
    exact transition_diff B A.base (π i) (π j) (π y) (A.maps i y hi) (A.maps j y hj)
  have h := (F.hasFDerivAt.comp (chartAt (B × V) i y) a.hasFDerivAt).fderiv.symm.trans
    (g.fderiv_eq.trans (b.hasFDerivAt.comp (chartAt (B × V) i y) F.hasFDerivAt).fderiv)
  have e : (chartD (B × V) i j y v).1 =
      fderiv ℝ (transition B (π i) (π j)) (chartAt (B × V) i y).1 v.1 :=
    congrArg (fun L : (B × V) →L[ℝ] B => L v) h
  rw [A.over i y hi] at e
  exact e

theorem chartD_vertical (A : Adapted B V π) (i j y : X)
    (hi : y ∈ (chartAt (B × V) i).source) (hj : y ∈ (chartAt (B × V) j).source)
    (v : V) :
    ((0 : B), (chartD (B × V) i j y (0,v)).2) = chartD (B × V) i j y (0,v) := by
  apply Prod.ext
  · change (0 : B) = (chartD (B × V) i j y (0,v)).1
    rw [chartD_fst A i j y hi hj]
    exact (map_zero (chartD B (π i) (π j) (π y))).symm
  · rfl

/-- Nondegeneracy in native tangent frames gives nondegeneracy of the
pullback, including its extension away from the chart. -/
theorem form_nd (A : Adapted B V π) (ω : X → Form (B × V))
    (nd : ∀ x, FiberNondegenerate (ω x)) (i : X) (q : B × V) :
    FiberNondegenerate (formIn (B × V) ω i q) := by
  classical
  intro v hv
  let y := (chartAt (B × V) i).symm q
  change ∀ w : V, ω y (frame (B × V) i y (0,v))
    (frame (B × V) i y (0,w)) = 0 at hv
  by_cases hi : y ∈ (chartAt (B × V) i).source
  · rw [frame_eq (B × V) i y hi] at hv
    have hy := mem_chart_source (B × V) y
    have h0 : (chartD (B × V) i y y (0,v)).2 = 0 := by
      apply nd y
      intro w
      have e := hv ((chartD (B × V) y i y (0,w)).2)
      rw [chartD_vertical A y i y hy hi w,
        chartD_inv (B × V) A.total y i y hy hi] at e
      rw [chartD_vertical A i y y hi hy v]
      exact e
    have hz := chartD_vertical A i y y hi hy v
    rw [h0] at hz
    have hzero : chartD (B × V) i y y (0,v) = 0 := hz.symm
    have e := chartD_inv (B × V) A.total i y y hi hy ((0 : B),v)
    rw [hzero, map_zero] at e
    exact (congrArg Prod.snd e).symm
  · have hf : frame (B × V) i y = ContinuousLinearMap.id ℝ (B × V) := by
      simp [frame, hi]
    rw [hf] at hv
    exact nd y v hv

theorem vertical_germ (A : Adapted B V π) (x : X) (U : X → V) :
    vectorIn (B × V) x (fun y => (0,U y)) =ᶠ[𝓝 (chartAt (B × V) x x)]
      (fun q => (0,verticalIn B V x U q)) := by
  filter_upwards [chart_germ (B × V) x x (mem_chart_source (B × V) x)] with q hq
  let y := (chartAt (B × V) x).symm q
  exact (chartD_vertical A y x y (mem_chart_source (B × V) y) hq.1 (U y)).symm

def verticalOf (i : X) (U : B × V → V) (y : X) : V :=
  (vectorOf (B × V) i (fun q => (0,U q)) y).2

theorem vertical_recover (A : Adapted B V π) (x : X) (U : B × V → V) :
    verticalIn B V x (verticalOf x U) =ᶠ[𝓝 (chartAt (B × V) x x)] U := by
  filter_upwards [chart_germ (B × V) x x (mem_chart_source (B × V) x)] with q hq
  let y := (chartAt (B × V) x).symm q
  have he : chartAt (B × V) x y = q := hq.2
  have hy := mem_chart_source (B × V) y
  change (chartD (B × V) y x y
    (0,(chartD (B × V) x y y (0,U (chartAt (B × V) x y))).2)).2 = U q
  rw [chartD_vertical A x y y hq.1 hy,
    chartD_inv (B × V) A.total x y y hq.1 hy, he]

/-- Restriction along the actual fiber coordinate inclusion t ↦ (s,t). -/
def fiberRestriction (α : B × V → Form (B × V)) (s : B) (t : V) : Form V :=
  fiberBlock (α (s,t))

/-- Exterior differentiation commutes with restriction to a fiber.
The differential of the fiber inclusion sends u to (0,u). -/
theorem fiber_exterior (α : B × V → Form (B × V)) (p : B × V)
    (hα : DifferentiableAt ℝ α p) (a b c : V) :
    exterior (fiberRestriction α p.1) p.2 a b c =
      exterior α p (0,a) (0,b) (0,c) := by
  let g : V → B × V := fun t => (p.1,t)
  have hg : DifferentiableAt ℝ g p.2 :=
    (differentiableAt_const p.1).prodMk differentiableAt_id
  have dg (u : V) : fderiv ℝ g p.2 u = (0,u) := by
    apply Prod.ext
    · have e : fderiv ℝ (fun _ : V => p.1) p.2 u = (fderiv ℝ g p.2 u).1 :=
        congrArg (fun L : V →L[ℝ] B => L u)
          ((ContinuousLinearMap.fst ℝ B V).hasFDerivAt.comp p.2 hg.hasFDerivAt).fderiv
      simpa using e.symm
    · have e : fderiv ℝ (id : V → V) p.2 u = (fderiv ℝ g p.2 u).2 :=
        congrArg (fun L : V →L[ℝ] V => L u)
          ((ContinuousLinearMap.snd ℝ B V).hasFDerivAt.comp p.2 hg.hasFDerivAt).fderiv
      simpa using e.symm
  let L : Form (B × V) →L[ℝ] Form V := fiberBlock
  have hd : DifferentiableAt ℝ α (g p.2) := hα
  have d (u v w : V) : fderiv ℝ (fiberRestriction α p.1) p.2 u v w =
      fderiv ℝ α p (0,u) (0,v) (0,w) := by
    -- Specify both normed spaces of forms before elaborating the restriction map.
    have e : fderiv ℝ (fun t => L (α (g t))) p.2 u =
        L (fderiv ℝ α (g p.2) (fderiv ℝ g p.2 u)) :=
      fderiv_linear_after_comp (D := V) (E := B × V)
        (F := Form (B × V)) (G := Form V) g α (by exact L) p.2 u hg hd
    rw [dg u] at e
    have ev := congrArg (fun T : Form V => T v w) e
    exact ev
  simp only [exterior, d]

private theorem bracket_fst {p : B × V} {H K : B × V → B × V} {b : B → B}
    (hH : DifferentiableAt ℝ H p) (hK : DifferentiableAt ℝ K p)
    (hb : DifferentiableAt ℝ b p.1)
    (proj : ∀ q, (H q).1 = b q.1) (vert : ∀ q, (K q).1 = 0) :
    (lieBracket ℝ H K p).1 = 0 := by
  let F := ContinuousLinearMap.fst ℝ B V
  have eH : F ∘ H = b ∘ F := funext proj
  have eK : F ∘ K = (fun _ => (0 : B)) := funext vert
  have hb' : DifferentiableAt ℝ b (F p) := hb
  have eh : (fderiv ℝ H p (K p)).1 = fderiv ℝ b p.1 (K p).1 := by
    have e := (F.hasFDerivAt.comp p hH.hasFDerivAt).fderiv.symm.trans
      ((congrArg (fun f : B × V → B => fderiv ℝ f p) eH).trans
        (hb'.hasFDerivAt.comp p F.hasFDerivAt).fderiv)
    exact congrArg (fun L : (B × V) →L[ℝ] B => L (K p)) e
  have ek : (fderiv ℝ K p (H p)).1 =
      fderiv ℝ (fun _ : B × V => (0 : B)) p (H p) := by
    have e := (F.hasFDerivAt.comp p hK.hasFDerivAt).fderiv.symm.trans
      (congrArg (fun f : B × V → B => fderiv ℝ f p) eK)
    exact congrArg (fun L : (B × V) →L[ℝ] B => L (H p)) e
  change (fderiv ℝ K p (H p)).1 - (fderiv ℝ H p (K p)).1 = 0
  rw [ek, eh, vert p]
  simp

/-- Relative Lie derivative of the fiber pairing. Every evaluation of ω
in this expression has two vertical arguments. -/
def fiberLie (ω : X → Form (B × V)) (H : X → B × V) (U W : X → V) (x : X) : ℝ :=
  along (B × V) H (fun y => ω y (0,U y) (0,W y)) x -
    ω x (0,(bracketAt (B × V) H (fun y => (0,U y)) x).2) (0,W x) -
    ω x (0,U x) (0,(bracketAt (B × V) H (fun y => (0,W y)) x).2)

/-- Infinitesimal preservation on the bundle, tested on arbitrary germs
of base vector fields and pairs of vertical vector fields. -/
def Preserves (f : X → S) (ω : X → Form (B × V))
    (L : X → B →L[ℝ] (B × V)) : Prop :=
  ∀ (x : X) (b : S → B) (U W : X → V),
    DifferentiableAt ℝ (vectorIn B (f x) b) (chartAt B (f x) (f x)) →
    DifferentiableAt ℝ (verticalIn B V x U) (chartAt (B × V) x x) →
    DifferentiableAt ℝ (verticalIn B V x W) (chartAt (B × V) x x) →
    fiberLie ω (fun y => L y (b (f y))) U W x = 0

variable [FiniteDimensional ℝ V]

/-- The real connection determined by orthogonality to the fiber. -/
def connection (ω : X → Form (B × V))
    (nd : ∀ x, FiberNondegenerate (ω x)) (x : X) : B →L[ℝ] (B × V) :=
  horizontalLift (ω x) (nd x)

def lifted (f : X → S) (ω : X → Form (B × V))
    (nd : ∀ x, FiberNondegenerate (ω x)) (b : S → B) (y : X) : B × V :=
  connection ω nd y (b (f y))

theorem connection_spec (A : Adapted B V π) (ω : X → Form (B × V))
    (nd : ∀ x, FiberNondegenerate (ω x)) (x : X) :
    (∀ b, projectionD B V π x (connection ω nd x b) = b) ∧
    (∀ z, z = connection ω nd x (projectionD B V π x z) ↔
      ∀ v, projectionD B V π x v = 0 → ω x z v = 0) := by
  rw [projectionD_eq A x]
  constructor
  · intro b
    exact horizontalLift_projects (ω x) (nd x) b
  · intro z
    change z = horizontalLift (ω x) (nd x) z.1 ↔
      ∀ v : B × V, v.1 = 0 → ω x z v = 0
    rw [eq_horizontalLift_iff]
    constructor
    · intro h v hv
      have e : v = (0,v.2) := Prod.ext hv rfl
      rw [e]
      exact h _
    · intro h w
      exact h (0,w) rfl

/-- The orthogonal lift constructed in native frames becomes the
orthogonal lift of the pulled-back form in each adapted chart. -/
theorem lift_germ (A : Adapted B V π) (ω : X → Form (B × V))
    (nd : ∀ x, FiberNondegenerate (ω x)) (x : X) (b : S → B) :
    vectorIn (B × V) x (lifted π ω nd b) =ᶠ[𝓝 (chartAt (B × V) x x)]
      (fun q => horizontalLift (formIn (B × V) ω x q) (form_nd A ω nd x q)
        (vectorIn B (π x) b q.1)) := by
  filter_upwards [chart_germ (B × V) x x (mem_chart_source (B × V) x)] with q hq
  let y := (chartAt (B × V) x).symm q
  have hy := mem_chart_source (B × V) y
  let z := connection ω nd y (b (π y))
  have hz : z.1 = b (π y) := horizontalLift_projects (ω y) (nd y) (b (π y))
  have hbase : (chartAt B (π x)).symm q.1 = π y := by
    have e : q.1 = chartAt B (π x) (π y) :=
      (congrArg Prod.fst hq.2).symm.trans (A.over x y hq.1)
    rw [e, (chartAt B (π x)).left_inv (A.maps x y hq.1)]
  have hp : (chartD (B × V) y x y z).1 = vectorIn B (π x) b q.1 := by
    rw [chartD_fst A y x y hy hq.1, hz]
    unfold vectorIn
    rw [hbase]
  change chartD (B × V) y x y z =
    horizontalLift (formIn (B × V) ω x q) (form_nd A ω nd x q)
      (vectorIn B (π x) b q.1)
  rw [← hp]
  apply (eq_horizontalLift_iff (formIn (B × V) ω x q) (form_nd A ω nd x q)
    (chartD (B × V) y x y z)).2
  intro v
  change ω y (frame (B × V) x y (chartD (B × V) y x y z))
    (frame (B × V) x y (0,v)) = 0
  rw [frame_eq (B × V) x y hq.1,
    chartD_inv (B × V) A.total y x y hy hq.1,
    ← chartD_vertical A x y y hq.1 hy v]
  exact horizontalLift_horizontal (ω y) (nd y) (b (π y)) _

theorem bracket_vertical (A : Adapted B V π) (ω : X → Form (B × V))
    (nd : ∀ x, FiberNondegenerate (ω x)) (x : X) (b : S → B) (U : X → V)
    (hω : ContDiffAt ℝ 1 (formIn (B × V) ω x) (chartAt (B × V) x x))
    (hb : DifferentiableAt ℝ (vectorIn B (π x) b) (chartAt (B × V) x x).1)
    (hU : DifferentiableAt ℝ (verticalIn B V x U) (chartAt (B × V) x x)) :
    (bracketAt (B × V) (lifted π ω nd b) (fun y => (0,U y)) x).1 = 0 := by
  unfold bracketAt
  rw [bracket_germ (lift_germ A ω nd x b) (vertical_germ A x U)]
  have hL := (horizontalLift_contDiffAt (formIn (B × V) ω x)
    (form_nd A ω nd x) hω).differentiableAt (by simp)
  have hb' : DifferentiableAt ℝ (fun q : B × V => vectorIn B (π x) b q.1)
      (chartAt (B × V) x x) := hb.comp _ differentiableAt_fst
  exact bracket_fst (hL.clm_apply hb') ((differentiableAt_const (0 : B)).prodMk hU) hb
    (fun q => horizontalLift_projects (formIn (B × V) ω x q) (form_nd A ω nd x q) _)
    (fun _ => rfl)

theorem fiberLie_chart (A : Adapted B V π) (ω : X → Form (B × V))
    (nd : ∀ x, FiberNondegenerate (ω x)) (x : X) (b : S → B) (U W : X → V)
    (hω : ContDiffAt ℝ 1 (formIn (B × V) ω x) (chartAt (B × V) x x))
    (hb : DifferentiableAt ℝ (vectorIn B (π x) b) (chartAt (B × V) x x).1)
    (hU : DifferentiableAt ℝ (verticalIn B V x U) (chartAt (B × V) x x))
    (hW : DifferentiableAt ℝ (verticalIn B V x W) (chartAt (B × V) x x)) :
    fiberLie ω (lifted π ω nd b) U W x =
      lieDerivative (formIn (B × V) ω x)
        (fun q => horizontalLift (formIn (B × V) ω x q) (form_nd A ω nd x q)
          (vectorIn B (π x) b q.1))
        (fun q => (0,verticalIn B V x U q)) (fun q => (0,verticalIn B V x W q))
        (chartAt (B × V) x x) := by
  have hv (Z : X → V)
      (hZ : DifferentiableAt ℝ (verticalIn B V x Z) (chartAt (B × V) x x)) :
      ((0 : B),(bracketAt (B × V) (lifted π ω nd b) (fun y => (0,Z y)) x).2) =
        bracketAt (B × V) (lifted π ω nd b) (fun y => (0,Z y)) x :=
    Prod.ext (bracket_vertical A ω nd x b Z hω hb hZ).symm rfl
  unfold fiberLie
  rw [hv U hU, hv W hW]
  exact (lieAt_chart (B × V) A.total ω (lifted π ω nd b)
    (fun y => (0,U y)) (fun y => (0,W y)) x).trans
    (lie_germ (lift_germ A ω nd x b) (vertical_germ A x U) (vertical_germ A x W))

/-- Passage between the global infinitesimal condition and the local
criterion. Test fields are recovered using inverse frame changes,
so only differentiability of their germs is needed. -/
private theorem preserves_chart (A : Adapted B V π) (ω : X → Form (B × V))
    (smooth : ∀ x, ContDiffAt ℝ 1 (formIn (B × V) ω x) (chartAt (B × V) x x))
    (skew : ∀ x a b, ω x a b = -ω x b a)
    (nd : ∀ x, FiberNondegenerate (ω x))
    (closed : ∀ (x : X) (a b c : V),
      exterior (formIn (B × V) ω x) (chartAt (B × V) x x) (0,a) (0,b) (0,c) = 0) :
    Preserves π ω (connection ω nd) ↔
      ∀ (x : X) (c : B × V) (u v : V),
        exterior (formIn (B × V) ω x) (chartAt (B × V) x x) c (0,u) (0,v) = 0 := by
  let criterion := fun x : X => horizontalLift_preserves_iff (formIn (B × V) ω x)
    (form_nd A ω nd x) (chartAt (B × V) x x) (smooth x)
    (form_skew (B × V) ω skew x) (closed x)
  constructor
  · intro hp x
    refine (criterion x).mp ?_
    intro b U W hb hU hW
    let b' := vectorOf B (π x) b
    let U' := verticalOf x U
    let W' := verticalOf x W
    have center := A.over x x (mem_chart_source (B × V) x)
    have eb : vectorIn B (π x) b' =ᶠ[𝓝 (chartAt (B × V) x x).1] b := by
      rw [center]
      exact vector_recover B A.base (π x) b
    have eu : verticalIn B V x U' =ᶠ[𝓝 (chartAt (B × V) x x)] U :=
      vertical_recover A x U
    have ew : verticalIn B V x W' =ᶠ[𝓝 (chartAt (B × V) x x)] W :=
      vertical_recover A x W
    have hb' := diff_of_germ eb hb
    have hU' := diff_of_germ eu hU
    have hW' := diff_of_germ ew hW
    have hbBase : DifferentiableAt ℝ (vectorIn B (π x) b')
        (chartAt B (π x) (π x)) := by
      rw [← center]
      exact hb'
    have h : fiberLie ω (lifted π ω nd b') U' W' x = 0 :=
      hp x b' U' W' hbBase hU' hW'
    rw [fiberLie_chart A ω nd x b' U' W' (smooth x) hb' hU' hW'] at h
    refine Eq.trans ?_ h
    apply lie_germ
    · have hc : ContinuousAt (fun q : B × V => q.1) (chartAt (B × V) x x) :=
        continuous_fst.continuousAt
      filter_upwards [hc.tendsto.eventually eb] with q hq
      exact congrArg (fun a : B => horizontalLift (formIn (B × V) ω x q)
        (form_nd A ω nd x q) a) hq.symm
    · filter_upwards [eu] with q hq
      exact congrArg (fun a : V => ((0 : B),a)) hq.symm
    · filter_upwards [ew] with q hq
      exact congrArg (fun a : V => ((0 : B),a)) hq.symm
  · intro h x b U W hb hU hW
    rw [← A.over x x (mem_chart_source (B × V) x)] at hb
    change fiberLie ω (lifted π ω nd b) U W x = 0
    rw [fiberLie_chart A ω nd x b U W (smooth x) hb hU hW]
    exact (criterion x).mpr (h x) (vectorIn B (π x) b)
      (verticalIn B V x U) (verticalIn B V x W) hb hU hW

/-- Lemma 4.8. Nondegeneracy and closedness are imposed on the actual
fiber restrictions. The conclusion tests the exterior differential on
two arbitrary vectors in the kernel of the bundle differential and an
unrestricted third tangent vector, in the order used in the paper. -/
theorem symplectic_iff_vertically_closed
    (A : Adapted B V π) (ω : X → Form (B × V))
    (smooth : ∀ x, ContDiffAt ℝ 1 (formIn (B × V) ω x) (chartAt (B × V) x x))
    (skew : ∀ x a b, ω x a b = -ω x b a)
    (nd : ∀ x, FiberNondegenerate (ω x))
    (closed : ∀ (x : X) (a b c : V),
      exterior (fiberRestriction (formIn (B × V) ω x) (chartAt (B × V) x x).1)
        (chartAt (B × V) x x).2 a b c = 0) :
    Preserves π ω (connection ω nd) ↔
      ∀ (x : X) (u v : TangentSpace 𝓘(ℝ,B × V) x),
        projectionD B V π x u = 0 → projectionD B V π x v = 0 →
        ∀ w : TangentSpace 𝓘(ℝ,B × V) x, exteriorAt (B × V) ω x u v w = 0 := by
  change Preserves π ω (connection ω nd) ↔
    ∀ (x : X) (u v : B × V), projectionD B V π x u = 0 →
      projectionD B V π x v = 0 → ∀ w : B × V, exteriorAt (B × V) ω x u v w = 0
  have hc (x : X) (a b c : V) :
      exterior (formIn (B × V) ω x) (chartAt (B × V) x x) (0,a) (0,b) (0,c) = 0 :=
    (fiber_exterior (formIn (B × V) ω x) (chartAt (B × V) x x)
      ((smooth x).differentiableAt (by simp)) a b c).symm.trans (closed x a b c)
  rw [preserves_chart A ω smooth skew nd hc]
  have cyclic (x : X) (u v w : B × V) :
      exteriorAt (B × V) ω x u v w =
        exterior (formIn (B × V) ω x) (chartAt (B × V) x x) w u v := by
    rw [exteriorAt_chart (B × V) A.total ω x
      ((smooth x).differentiableAt (by simp)) skew]
    unfold exterior
    ring
  constructor
  · intro h x u v hu hv w
    rw [projectionD_eq A x] at hu hv
    have eu : u = ((0 : B),u.2) := Prod.ext hu rfl
    have ev : v = ((0 : B),v.2) := Prod.ext hv rfl
    rw [cyclic x, eu, ev]
    exact h x w u.2 v.2
  · intro h x w u v
    have hz (a : V) : projectionD B V π x (0,a) = 0 :=
      congrArg (fun L : (B × V) →L[ℝ] B => L (0,a)) (projectionD_eq A x)
    have e := h x (0,u) (0,v) (hz u) (hz v) w
    rw [cyclic x] at e
    exact e

end Bundles

end NzLean.RelativelyKahlerFibrations.VerticalClosure48

end
