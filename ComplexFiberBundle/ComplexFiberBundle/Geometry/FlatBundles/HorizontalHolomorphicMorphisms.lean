import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import ComplexFiberBundle.Analysis.ComplexAnalysis.RealComplexDerivative
import ComplexFiberBundle.Geometry.ParallelTransport.CompleteFlatLift

/-!
Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
§3, Lemma 3.20, line 1380 of the supplied paper.

This is the morphism criterion used in Theorem 3.21. The projections are
holomorphic maps of the project's complex manifolds, with holomorphic
whole-fiber trivializations. The connections use the project's actual
TangentSequence.HorizontalLift. We spell out their holomorphic dependence
in ordinary tangent charts so that no additional adapted atlas is required.

The proof only uses the pointwise complex-linear splitting property of
the connections. It requires neither completeness nor zero curvature.
The construction of the moduli spaces and comparison for Theorems 1.16
and 6.32 remains a separate geometric problem.
-/

noncomputable section

open Set Filter
open NonlinearHodge NonlinearHodge.PaperGeometry
open FlatCharts
open scoped Manifold Topology ContDiff

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.HolomorphicConnections.Lemma320

universe u

/-- The manifold differential displayed in model vector spaces. -/
private def D (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E G : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace E X] [ChartedSpace G Y] (a : X → Y) (x : X) :
    E →L[𝕜] G :=
  mfderiv 𝓘(𝕜,E) 𝓘(𝕜,G) a x

private theorem rangeSelf (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    Set.range (𝓘(𝕜,E) : E → E) = Set.univ :=
  Set.ext fun z => ⟨fun _ => Set.mem_univ z, fun _ => ⟨z, rfl⟩⟩

section Calculus

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E G H : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [ChartedSpace E X] [ChartedSpace G Y]
    [ChartedSpace H Z] {a : X → Y} {x : X}

private theorem chartDiff
    (ha : MDifferentiableAt 𝓘(𝕜,E) 𝓘(𝕜,G) a x) :
    DifferentiableAt 𝕜 (writtenInExtChartAt 𝓘(𝕜,E) 𝓘(𝕜,G) x a)
      (extChartAt 𝓘(𝕜,E) x x) := by
  rw [mdifferentiableAt_iff] at ha
  have hd := ha.2
  rwa [rangeSelf 𝕜 E, differentiableWithinAt_univ] at hd

private theorem chartD
    (ha : MDifferentiableAt 𝓘(𝕜,E) 𝓘(𝕜,G) a x) :
    D 𝕜 E G a x = fderiv 𝕜 (writtenInExtChartAt 𝓘(𝕜,E) 𝓘(𝕜,G) x a)
      (extChartAt 𝓘(𝕜,E) x x) := by
  unfold D mfderiv
  split
  · rw [rangeSelf 𝕜 E, fderivWithin_univ]
    apply ContinuousLinearMap.ext
    intro v
    rfl
  · contradiction

private theorem hasD
    (ha : MDifferentiableAt 𝓘(𝕜,E) 𝓘(𝕜,G) a x) :
    HasFDerivAt (writtenInExtChartAt 𝓘(𝕜,E) 𝓘(𝕜,G) x a)
      (D 𝕜 E G a x) (extChartAt 𝓘(𝕜,E) x x) := by
  rw [chartD ha]
  exact (chartDiff ha).hasFDerivAt

private theorem compD {b : Y → Z}
    (hb : MDifferentiableAt 𝓘(𝕜,G) 𝓘(𝕜,H) b (a x))
    (ha : MDifferentiableAt 𝓘(𝕜,E) 𝓘(𝕜,G) a x) (v : E) :
    D 𝕜 E H (b ∘ a) x v = D 𝕜 G H b (a x) (D 𝕜 E G a x v) := by
  unfold D
  rw [mfderiv_comp x hb ha] <;> rfl

private theorem pairMD {c : X → Z}
    (ha : MDifferentiableAt 𝓘(𝕜,E) 𝓘(𝕜,G) a x)
    (hc : MDifferentiableAt 𝓘(𝕜,E) 𝓘(𝕜,H) c x) :
    MDifferentiableAt 𝓘(𝕜,E) (𝓘(𝕜,G).prod 𝓘(𝕜,H))
      (fun z => (a z, c z)) x := by
  rw [mdifferentiableAt_iff]
  exact ⟨ha.continuousAt.prodMk hc.continuousAt,
    ((chartDiff ha).prodMk (chartDiff hc)).differentiableWithinAt⟩

private theorem pairD {c : X → Z}
    (ha : MDifferentiableAt 𝓘(𝕜,E) 𝓘(𝕜,G) a x)
    (hc : MDifferentiableAt 𝓘(𝕜,E) 𝓘(𝕜,H) c x) (v : E) :
    (mfderiv 𝓘(𝕜,E) (𝓘(𝕜,G).prod 𝓘(𝕜,H))
      (fun z => (a z, c z)) x v : G × H) =
      (D 𝕜 E G a x v, D 𝕜 E H c x v) := by
  have h := pairMD ha hc
  unfold mfderiv
  split
  · rw [rangeSelf 𝕜 E, fderivWithin_univ]
    exact congrArg (fun L : E →L[𝕜] (G × H) => L v)
      ((hasD ha).prodMk (hasD hc)).fderiv
  · contradiction

private theorem sndMD {p : X → Y × Z}
    (hp : MDifferentiableAt 𝓘(𝕜,E) (𝓘(𝕜,G).prod 𝓘(𝕜,H)) p x) :
    MDifferentiableAt 𝓘(𝕜,E) 𝓘(𝕜,H) (fun z => (p z).2) x := by
  have hcont := hp.continuousAt
  rw [mdifferentiableAt_iff] at hp ⊢
  have hd := hp.2
  rw [rangeSelf 𝕜 E, differentiableWithinAt_univ] at hd
  exact ⟨hcont.snd, hd.snd.differentiableWithinAt⟩

private theorem fixedD (b : Y) (x : X) (v : E) :
    D 𝕜 E G (fun _ : X => b) x v = 0 := by
  have hb : MDifferentiableAt 𝓘(𝕜,E) 𝓘(𝕜,G) (fun _ : X => b) x := by
    apply mdifferentiableAt_const
  rw [chartD hb]
  change fderiv 𝕜 (fun _ : E => chartAt G b b) (chartAt E x x) v = 0
  simp

private theorem germIdD {j : X → X}
    (hj : MDifferentiableAt 𝓘(𝕜,E) 𝓘(𝕜,E) j x)
    (he : j =ᶠ[𝓝 x] id) (v : E) : D 𝕜 E E j x v = v := by
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source E x
  have hc : c x ∈ c.target := c.map_source hx
  have ht : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    simpa only [c.left_inv hx] using (c.symm.continuousAt hc).tendsto
  have h0 : j x = x := he.eq_of_nhds
  have hj' : ∀ᶠ t in 𝓝 x, j t = t := he
  have near : (fun z => chartAt E (j x) (j (c.symm z))) =ᶠ[𝓝 (c x)]
      (fun z => z) := by
    filter_upwards [ht.eventually hj', c.open_target.mem_nhds hc] with z hz hzt
    rw [h0, hz]
    exact c.right_inv hzt
  have hd : HasFDerivAt (fun z => chartAt E (j x) (j (c.symm z)))
      (ContinuousLinearMap.id 𝕜 E) (c x) :=
    (ContinuousLinearMap.id 𝕜 E).hasFDerivAt.congr_of_eventuallyEq near
  have hL : D 𝕜 E E j x = ContinuousLinearMap.id 𝕜 E :=
    (hasD hj).unique hd
  exact congrArg (fun L : E →L[𝕜] E => L v) hL

end Calculus

section RealDifferentials

variable {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]
    [IsScalarTower ℝ ℂ G]
    {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [ChartedSpace E X] [ChartedSpace G Z] {a : X → Z} {x : X}

private theorem realMD
    (ha : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,G) a x) :
    MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,G) a x := by
  rw [mdifferentiableAt_iff]
  exact ⟨ha.continuousAt,
    ((hasD ha).restrictScalars ℝ).differentiableAt.differentiableWithinAt⟩

/-- The real differential of a holomorphic map is its complex differential
with scalars restricted to the reals. -/
private theorem realD
    (ha : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,G) a x) (v : E) :
    D ℝ E G a x v = D ℂ E G a x v := by
  rw [chartD (realMD ha)]
  exact congrArg (fun L : E →L[ℝ] G => L v)
    ((hasD ha).restrictScalars ℝ).fderiv

private theorem complexOfI
    (ha : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,G) a x)
    (hi : ∀ v, D ℝ E G a x (Complex.I • v) = Complex.I • D ℝ E G a x v) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,G) a x := by
  apply mdifferentiableAt_of_complex_realChartDerivative ha.continuousAt
  · exact chartDiff ha
  · intro v
    have h := hi v
    rw [chartD ha] at h
    exact h

/-- Differentiate the equation over the base by the real chain rule. -/
private theorem projectedD {P S : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [TopologicalSpace S] [ChartedSpace P S]
    {p : X → S} {q : Z → S}
    (ha : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,G) a x)
    (hp : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,P) p x)
    (hq : MDifferentiableAt 𝓘(ℂ,G) 𝓘(ℂ,P) q (a x))
    (over : ∀ z, q (a z) = p z) (v : E) :
    D ℂ G P q (a x) (D ℝ E G a x v) = D ℂ E P p x v := by
  letI := NormedSpace.restrictScalars ℝ ℂ P
  have eq : q ∘ a = p := funext over
  rw [← realD hq, ← compD (realMD hq) ha v, eq, realD hp]

/-- Holomorphicity along a holomorphic parametrization gives complex
linearity on the image of its differential. -/
private theorem imageI {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace Y] [ChartedSpace V Y]
    {p : Y → X} {y : Y}
    (hp : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,E) p y) (he : p y = x)
    (ha : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,G) a x)
    (hap : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,G) (a ∘ p) y) (w : V) :
    D ℝ E G a x (Complex.I • D ℂ V E p y w) =
      Complex.I • D ℝ E G a x (D ℂ V E p y w) := by
  subst x
  letI := NormedSpace.restrictScalars ℝ ℂ V
  have hcomp (u : V) : D ℝ E G a (p y) (D ℂ V E p y u) =
      D ℂ V G (a ∘ p) y u := by
    rw [← realD hp u, ← compD ha (realMD hp) u, realD hap u]
  rw [← map_smul (D ℂ V E p y) Complex.I w, hcomp, hcomp, map_smul]

end RealDifferentials

/-- An inclusion of horizontal images over the identity on the base
forces equality of the lifts of each base vector. Splitting off the
horizontal part then extends complex linearity to the full tangent. -/
private theorem splitI {E G P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    (d : E →L[ℝ] G) (p : E →L[ℂ] P) (q : G →L[ℂ] P)
    (s : P → E) (t : P → G)
    (hs : ∀ b, p (s b) = b) (ht : ∀ b, q (t b) = b)
    (si : ∀ b, s (Complex.I • b) = Complex.I • s b)
    (ti : ∀ b, t (Complex.I • b) = Complex.I • t b)
    (over : ∀ v, q (d v) = p v)
    (hor : ∀ b, ∃ c, d (s b) = t c)
    (vert : ∀ w, p w = 0 → d (Complex.I • w) = Complex.I • d w)
    (v : E) : d (Complex.I • v) = Complex.I • d v := by
  have lift (b : P) : d (s b) = t b := by
    obtain ⟨c, hc⟩ := hor b
    have hcb : c = b := calc
      c = q (t c) := (ht c).symm
      _ = q (d (s b)) := congrArg q hc.symm
      _ = p (s b) := over (s b)
      _ = b := hs b
    exact hc.trans (congrArg t hcb)
  have horizontal (b : P) : d (Complex.I • s b) = Complex.I • d (s b) := by
    rw [← si b, lift (Complex.I • b), lift b, ti b]
  have add (w : E) (hw : p w = 0) (b : P) :
      d (Complex.I • (w + s b)) = Complex.I • d (w + s b) := by
    rw [smul_add, map_add, map_add, smul_add, vert w hw, horizontal b]
  have hv : p (v - s (p v)) = 0 := by rw [map_sub, hs, sub_self]
  simpa only [sub_add_cancel] using add (v - s (p v)) hv (p v)

section Fibers

variable {X X' S Y Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace S]
    [TopologicalSpace Y] [TopologicalSpace Y']
    {f : X → S} {g : X' → S}

/-- The inverse trivialization on the slice with fixed base coordinate. -/
def fiberParam (e : Bundle.Trivialization Y f) (s : S) (y : Y) : X :=
  e.toOpenPartialHomeomorph.symm (s, y)

/-- The actual restriction of F to the fiber over s in the given
holomorphic trivializations of the two bundles. -/
def fiberMap (e : Bundle.Trivialization Y f) (d : Bundle.Trivialization Y' g)
    (F : X → X') (s : S) (y : Y) : Y' :=
  (d (F (fiberParam e s y))).2

private theorem sourceOf {e : Bundle.Trivialization Y f} {s : S} {x : X}
    (hs : s ∈ e.baseSet) (h : f x = s) : x ∈ e.source := by
  rw [e.source_eq]
  change f x ∈ e.baseSet
  rw [h]
  exact hs

private theorem targetOf {e : Bundle.Trivialization Y f} {s : S}
    (hs : s ∈ e.baseSet) (y : Y) : (s, y) ∈ e.target := by
  rw [e.target_eq]
  exact ⟨hs, Set.mem_univ y⟩

private theorem paramLabel {e : Bundle.Trivialization Y f} {s : S} {x : X}
    (hx : x ∈ e.source) (h : f x = s) : fiberParam e s (e x).2 = x := by
  have hl := e.toOpenPartialHomeomorph.left_inv hx
  have ht : e x ∈ e.target := e.toOpenPartialHomeomorph.map_source hx
  rw [e.target_eq] at ht
  have hp : f (e.toOpenPartialHomeomorph.symm ((e x).1, (e x).2)) = (e x).1 :=
    e.proj_symm_apply' ht.1
  have hf : f x = (e x).1 := (congrArg f hl).symm.trans hp
  rw [← h, hf]
  exact hl

variable {E G P V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [ChartedSpace E X] [ChartedSpace G X'] [ChartedSpace P S]
    [ChartedSpace V Y] [ChartedSpace W Y']

private theorem paramHol {e : Bundle.Trivialization Y f} {s : S}
    (hs : s ∈ e.baseSet)
    (inv : ∀ q, q ∈ e.target → MDifferentiableAt (𝓘(ℂ,P).prod 𝓘(ℂ,V))
      𝓘(ℂ,E) e.toOpenPartialHomeomorph.symm q) (y : Y) :
    MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,E) (fiberParam e s) y := by
  have hc : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,P) (fun _ : Y => s) y := by
    apply mdifferentiableAt_const
  have hi : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V) (id : Y → Y) y := by
    apply mdifferentiableAt_id
  exact (inv (s, y) (targetOf hs y)).comp y (pairMD hc hi)

/-- Holomorphicity of the restriction with values in the target fiber
is equivalent to holomorphicity of the parametrized restriction with
values in the target total space. -/
private theorem fiberHol_iff {e : Bundle.Trivialization Y f}
    {d : Bundle.Trivialization Y' g} {s : S} {F : X → X'}
    (over : ∀ x, g (F x) = f x) (he : s ∈ e.baseSet) (hd : s ∈ d.baseSet)
    (fwd : ∀ z, z ∈ d.source → MDifferentiableAt 𝓘(ℂ,G)
      (𝓘(ℂ,P).prod 𝓘(ℂ,W)) d z)
    (inv : ∀ q, q ∈ d.target → MDifferentiableAt (𝓘(ℂ,P).prod 𝓘(ℂ,W))
      𝓘(ℂ,G) d.toOpenPartialHomeomorph.symm q) :
    MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,W) (fiberMap e d F s) ↔
      MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,G) (F ∘ fiberParam e s) := by
  have hb (y : Y) : g ((F ∘ fiberParam e s) y) = s :=
    (over (fiberParam e s y)).trans (e.proj_symm_apply' he)
  have hx (y : Y) : (F ∘ fiberParam e s) y ∈ d.source :=
    sourceOf hd (hb y)
  constructor
  · intro h
    have eq : F ∘ fiberParam e s = fiberParam d s ∘ fiberMap e d F s := by
      funext y
      exact (paramLabel (hx y) (hb y)).symm
    rw [eq]
    intro y
    exact (paramHol hd inv (fiberMap e d F s y)).comp y (h y)
  · intro h y
    exact (sndMD (fwd _ (hx y))).comp y (h y)

/-- Every vector in the kernel of the projection differential is tangent
to the fixed-base slice. The inverse trivialization has the same derivative
on such vectors whether the first coordinate varies or is fixed. -/
private theorem verticalInSlice {e : Bundle.Trivialization Y f} {x : X}
    (hs : f x ∈ e.baseSet)
    (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,P) f x)
    (he : MDifferentiableAt 𝓘(ℂ,E) (𝓘(ℂ,P).prod 𝓘(ℂ,V)) e x)
    (inv : ∀ q, q ∈ e.target → MDifferentiableAt (𝓘(ℂ,P).prod 𝓘(ℂ,V))
      𝓘(ℂ,E) e.toOpenPartialHomeomorph.symm q)
    (v : E) (hv : D ℂ E P f x v = 0) :
    ∃ w : V, D ℂ V E (fiberParam e (f x)) (e x).2 w = v := by
  let l : X → Y := fun z => (e z).2
  let r : S × Y → X := e.toOpenPartialHomeomorph.symm
  let c : X → S := fun _ => f x
  let p : X → S × Y := fun z => (f z, l z)
  let q : X → S × Y := fun z => (c z, l z)
  have hl : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,V) l x := sndMD he
  have hc : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,P) c x := by
    unfold c
    apply mdifferentiableAt_const
  have hp : MDifferentiableAt 𝓘(ℂ,E) (𝓘(ℂ,P).prod 𝓘(ℂ,V)) p x :=
    pairMD hf hl
  have hq : MDifferentiableAt 𝓘(ℂ,E) (𝓘(ℂ,P).prod 𝓘(ℂ,V)) q x :=
    pairMD hc hl
  have hr : MDifferentiableAt (𝓘(ℂ,P).prod 𝓘(ℂ,V)) 𝓘(ℂ,E) r (p x) :=
    inv (f x, l x) (targetOf hs (l x))
  have hrq : MDifferentiableAt (𝓘(ℂ,P).prod 𝓘(ℂ,V)) 𝓘(ℂ,E) r (q x) := hr
  have h0 : D ℂ E P c x v = 0 := fixedD (f x) x v
  have same :
      (mfderiv 𝓘(ℂ,E) (𝓘(ℂ,P).prod 𝓘(ℂ,V)) q x v : P × V) =
        mfderiv 𝓘(ℂ,E) (𝓘(ℂ,P).prod 𝓘(ℂ,V)) p x v := by
    have hqv := pairD hc hl v
    have hpv := pairD hf hl v
    rw [h0] at hqv
    rw [hv] at hpv
    exact hqv.trans hpv.symm
  have sameComp : D ℂ E E (r ∘ q) x v = D ℂ E E (r ∘ p) x v := by
    unfold D
    rw [mfderiv_comp x hrq hq, mfderiv_comp x hr hp]
    exact congrArg (fun w : P × V =>
      (mfderiv (𝓘(ℂ,P).prod 𝓘(ℂ,V)) 𝓘(ℂ,E) r (p x) w : E)) same
  have hx : x ∈ e.source := sourceOf hs rfl
  have near : r ∘ p =ᶠ[𝓝 x] id := by
    filter_upwards [e.toOpenPartialHomeomorph.open_source.mem_nhds hx] with z hz
    exact paramLabel (e := e) (x := z) (s := f z) hz rfl
  refine ⟨D ℂ E V l x v, ?_⟩
  calc
    D ℂ V E (fiberParam e (f x)) (l x) (D ℂ E V l x v) =
        D ℂ E E (fiberParam e (f x) ∘ l) x v :=
      (compD (paramHol hs inv (l x)) hl v).symm
    _ = D ℂ E E (r ∘ q) x v := rfl
    _ = D ℂ E E (r ∘ p) x v := sameComp
    _ = v := germIdD (hr.comp x hp) near v

end Fibers

/-- The right-inverse equation of the project's horizontal lift. -/
private theorem projectLift {X S : ComplexManifold.{u}}
    {f : X.carrier → S.carrier} {x : X.carrier}
    (L : TangentSequence.HorizontalLift (E := X.model) (B := S.model) f x)
    (v : S.model) : D ℂ X.model S.model f x (L.val v) = v := by
  have h := L.2
  exact h v

/-- The local expression of the bundle map from the pullback of TS to TX.
For total and base charts c and d, put y = c⁻¹(z). The input v represents
a base vector in the d-chart. Its lifted vector in the c-chart is
Dc(y) applied to L(y) applied to D(d⁻¹)(d(f(y))) v.
Holomorphicity of these expressions on the chart domains is the ordinary
coordinate definition of a holomorphic splitting. -/
def liftCoordinates {X S : ComplexManifold.{u}}
    (f : ComplexManifold.HolomorphicMap X S)
    (L : (x : X.carrier) → TangentSequence.HorizontalLift
      (E := X.model) (B := S.model) f.toFun x)
    (a : X.carrier) (b : S.carrier) (z : X.model × S.model) : X.model :=
  let c := chartAt X.model a
  let d := chartAt S.model b
  let y := c.symm z.1
  let v : S.model := D ℂ S.model S.model (fun w : S.model => d.symm w)
    (d (f.toFun y)) z.2
  D ℂ X.model X.model (fun t : X.carrier => c t) y ((L y).val v)

/-- Li–Sheng, Lemma 3.20. The two connection parameters are complex-linear
right inverses of the projection differentials whose local expressions
are holomorphic in the point and the base tangent vector. The covering
trivializations and their inverses are holomorphic on their open domains.
The left side uses the real manifold differential and holomorphic fiber
restrictions. The right side uses the complex manifold differential.
In both cases the existential quantifier expresses inclusion of the
horizontal images. The real tangent of a complex manifold is represented
by the underlying real vector space of its complex tangent model. -/
theorem fiberwiseFlatIffHolomorphicHorizontal
    {X X' S Y Y' : ComplexManifold.{u}}
    (f : ComplexManifold.HolomorphicMap X S)
    (g : ComplexManifold.HolomorphicMap X' S)
    (σ : {s : ((x : X.carrier) → TangentSequence.HorizontalLift
        (E := X.model) (B := S.model) f.toFun x) //
      ∀ (a : X.carrier) (b : S.carrier) (x : X.carrier),
        x ∈ (chartAt X.model a).source →
        f.toFun x ∈ (chartAt S.model b).source →
        ∀ v : S.model, DifferentiableAt ℂ (liftCoordinates f s a b)
          (chartAt X.model a x, v)})
    (τ : {t : ((x : X'.carrier) → TangentSequence.HorizontalLift
        (E := X'.model) (B := S.model) g.toFun x) //
      ∀ (a : X'.carrier) (b : S.carrier) (x : X'.carrier),
        x ∈ (chartAt X'.model a).source →
        g.toFun x ∈ (chartAt S.model b).source →
        ∀ v : S.model, DifferentiableAt ℂ (liftCoordinates g t a b)
          (chartAt X'.model a x, v)})
    (e : ∀ _ : S.carrier, Bundle.Trivialization Y.carrier f.toFun)
    (d : ∀ _ : S.carrier, Bundle.Trivialization Y'.carrier g.toFun)
    (cover : ∀ b, b ∈ (e b).baseSet)
    (cover' : ∀ b, b ∈ (d b).baseSet)
    (forward : ∀ b x, x ∈ (e b).source → MDifferentiableAt 𝓘(ℂ,X.model)
      (𝓘(ℂ,S.model).prod 𝓘(ℂ,Y.model)) (e b) x)
    (inverse : ∀ b q, q ∈ (e b).target → MDifferentiableAt
      (𝓘(ℂ,S.model).prod 𝓘(ℂ,Y.model)) 𝓘(ℂ,X.model)
      (e b).toOpenPartialHomeomorph.symm q)
    (forward' : ∀ b x, x ∈ (d b).source → MDifferentiableAt 𝓘(ℂ,X'.model)
      (𝓘(ℂ,S.model).prod 𝓘(ℂ,Y'.model)) (d b) x)
    (inverse' : ∀ b q, q ∈ (d b).target → MDifferentiableAt
      (𝓘(ℂ,S.model).prod 𝓘(ℂ,Y'.model)) 𝓘(ℂ,X'.model)
      (d b).toOpenPartialHomeomorph.symm q)
    (F : X.carrier → X'.carrier) (over : ∀ x, g.toFun (F x) = f.toFun x)
    (smooth :
      letI := NormedSpace.restrictScalars ℝ ℂ X.model
      letI := NormedSpace.restrictScalars ℝ ℂ X'.model
      ContMDiff 𝓘(ℝ,X.model) 𝓘(ℝ,X'.model) ∞ F) :
    letI := NormedSpace.restrictScalars ℝ ℂ X.model
    letI := NormedSpace.restrictScalars ℝ ℂ X'.model
    ((∀ b, MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y'.model)
        (fiberMap (e b) (d b) F b)) ∧
      (∀ x (v : S.model), ∃ w : S.model,
        mfderiv 𝓘(ℝ,X.model) 𝓘(ℝ,X'.model) F x ((σ.val x).val v) =
          (τ.val (F x)).val w)) ↔
    (MDifferentiable 𝓘(ℂ,X.model) 𝓘(ℂ,X'.model) F ∧
      (∀ x (v : S.model), ∃ w : S.model,
        mfderiv 𝓘(ℂ,X.model) 𝓘(ℂ,X'.model) F x ((σ.val x).val v) =
          (τ.val (F x)).val w)) := by
  letI := NormedSpace.restrictScalars ℝ ℂ X.model
  letI := NormedSpace.restrictScalars ℝ ℂ X'.model
  have sm : ContMDiff 𝓘(ℝ,X.model) 𝓘(ℝ,X'.model) ∞ F := smooth
  have hF : MDifferentiable 𝓘(ℝ,X.model) 𝓘(ℝ,X'.model) F :=
    sm.mdifferentiable (by simp)
  have hf : MDifferentiable 𝓘(ℂ,X.model) 𝓘(ℂ,S.model) f.toFun := f.holomorphic
  have hg : MDifferentiable 𝓘(ℂ,X'.model) 𝓘(ℂ,S.model) g.toFun := g.holomorphic
  have sliceHol (b : S.carrier) (y : Y.carrier) :
      MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,X.model) (fiberParam (e b) b) y :=
    paramHol (cover b) (inverse b) y
  have onFiber (b : S.carrier) :
      MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y'.model) (fiberMap (e b) (d b) F b) ↔
      MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,X'.model) (F ∘ fiberParam (e b) b) :=
    fiberHol_iff (V := Y.model) over (cover b) (cover' b) (forward' b) (inverse' b)
  refine Iff.intro ?_ ?_
  · rintro ⟨fib, hor⟩
    have hol : MDifferentiable 𝓘(ℂ,X.model) 𝓘(ℂ,X'.model) F := by
      intro x
      have vertical (v : X.model) (hv : D ℂ X.model S.model f.toFun x v = 0) :
          D ℝ X.model X'.model F x (Complex.I • v) =
            Complex.I • D ℝ X.model X'.model F x v := by
        have hx : x ∈ (e (f.toFun x)).source := sourceOf (cover (f.toFun x)) rfl
        obtain ⟨w, hw⟩ := verticalInSlice (cover (f.toFun x)) (hf x)
          (forward (f.toFun x) x hx) (inverse (f.toFun x)) v hv
        let y := (e (f.toFun x) x).2
        have hy : fiberParam (e (f.toFun x)) (f.toFun x) y = x := paramLabel hx rfl
        have h := imageI (sliceHol (f.toFun x) y) hy (hF x)
          ((onFiber (f.toFun x)).mp (fib (f.toFun x)) y) w
        rw [← hw]
        exact h
      apply complexOfI (hF x)
      exact splitI (D ℝ X.model X'.model F x)
        (D ℂ X.model S.model f.toFun x) (D ℂ X'.model S.model g.toFun (F x))
        (fun b => (σ.val x).val b) (fun b => (τ.val (F x)).val b)
        (projectLift (X := X) (S := S) (σ.val x))
        (projectLift (X := X') (S := S) (τ.val (F x)))
        (fun b => map_smul (σ.val x).val Complex.I b)
        (fun b => map_smul (τ.val (F x)).val Complex.I b)
        (projectedD (hF x) (hf x) (hg (F x)) over) (hor x) vertical
    refine ⟨hol, ?_⟩
    intro x v
    obtain ⟨w, hw⟩ := hor x v
    exact ⟨w, (realD (hol x) ((σ.val x).val v)).symm.trans hw⟩
  · rintro ⟨hol, hor⟩
    refine ⟨?_, ?_⟩
    · intro b
      apply (onFiber b).mpr
      intro y
      exact (hol _).comp y (sliceHol b y)
    · intro x v
      obtain ⟨w, hw⟩ := hor x v
      exact ⟨w, (realD (hol x) ((σ.val x).val v)).trans hw⟩

end NzLean.HolomorphicConnections.Lemma320

end
