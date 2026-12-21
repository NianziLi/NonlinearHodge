import NonlinearBKNMorphism.Geometry.KahlerFibrations.ConnectedActionPreservesKahlerClass

/-!
Li–Sheng, arXiv:2602.13838v3, §5, proof of Lemma 5.26, near line 2205.
This is the metric realization step in the properness argument.
We use the project's real tensor fields, chart differentials, pullbacks
and fixed de Rham class H0.

In holomorphic coordinates J is multiplication by I. Inserting J therefore
reindexes the scalar coefficient seminorms of every derivative order.
The inverse reindexing inserts -J. The joint holomorphic action supplies
the complex linearity of chart changes and action differentials.
-/

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass

namespace NzLean.NonlinearHarmonicMetrics.KahlerMetricRealization

/-- Smooth symmetric positive definite real bilinear tensor fields. -/
def RiemannianMetrics (E Y : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace Y] [ChartedSpace E Y] :
    Set (Y → Bil E) :=
  {q | (∀ (y : Y) (u v : E), q y u v = q y v u) ∧
    (∀ (y : Y) (v : E), v ≠ 0 → 0 < q y v v) ∧
    ∀ a : Y, ∀ z ∈ (chartAt E a).target,
      ContDiffAt ℝ ∞ (twoChart q a) z}

/-- A compact coordinate set, derivative order, smooth local center
and pair of coordinate vectors specifying a scalar coefficient. -/
structure Probe (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] where
  a : Y
  n : ℕ
  K : Set E
  compact : IsCompact K
  inside : K ⊆ (chartAt E a).target
  center : E → ℝ
  smooth : ∀ z ∈ (chartAt E a).target, ContDiffAt ℝ ∞ center z
  u : E
  v : E

private lemma i_twice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (v : V) : Complex.I • (Complex.I • v) = -v := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

private lemma smooth_post {D V : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : V →L[ℝ] V) {f : D → V} {x : D}
    (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun z => P (f z)) x := by
  have hP : ContDiff ℝ ∞ P := P.contDiff
  exact hP.contDiffAt.comp x hf

/-- Reindexing the defining real-valued functions in both directions
identifies the source topology with the induced topology. -/
private theorem reindexEmbedding {X Z ι : Type*}
    (F : X → ι → ℝ) (B : Z → ι → ℝ) (f : X → Z)
    (p q : ι → ι) (hi : Function.Injective f)
    (hp : ∀ x i, B (f x) i = F x (p i))
    (hq : ∀ x i, F x i = B (f x) (q i)) :
    letI : TopologicalSpace X := TopologicalSpace.induced F inferInstance
    letI : TopologicalSpace Z := TopologicalSpace.induced B inferInstance
    Topology.IsEmbedding f := by
  letI : TopologicalSpace X := TopologicalSpace.induced F inferInstance
  letI : TopologicalSpace Z := TopologicalSpace.induced B inferInstance
  change Topology.IsEmbedding f
  let relabel (s : ι → ι) (w : ι → ℝ) : ι → ℝ := fun i => w (s i)
  have hc (s : ι → ι) : Continuous (relabel s) :=
    continuous_pi fun i => continuous_apply (s i)
  have same : TopologicalSpace.induced F inferInstance =
      TopologicalSpace.induced f (TopologicalSpace.induced B inferInstance) := by
    apply TopologicalSpace.ext
    funext U
    apply propext
    change (∃ V : Set (ι → ℝ), IsOpen V ∧ F ⁻¹' V = U) ↔
      ∃ W : Set Z, (∃ V : Set (ι → ℝ), IsOpen V ∧ B ⁻¹' V = W) ∧ f ⁻¹' W = U
    constructor
    · rintro ⟨V, hV, rfl⟩
      refine ⟨B ⁻¹' (relabel q ⁻¹' V),
        ⟨relabel q ⁻¹' V, hV.preimage (hc q), rfl⟩, ?_⟩
      apply Set.ext
      intro x
      change (fun i => B (f x) (q i)) ∈ V ↔ F x ∈ V
      have he : F x = fun i => B (f x) (q i) := funext (hq x)
      rw [he]
    · rintro ⟨W, ⟨V, hV, rfl⟩, rfl⟩
      refine ⟨relabel p ⁻¹' V, hV.preimage (hc p), ?_⟩
      apply Set.ext
      intro x
      change (fun i => F x (p i)) ∈ V ↔ B (f x) ∈ V
      have he : B (f x) = fun i => F x (p i) := funext (hp x)
      rw [he]
  exact ⟨⟨same⟩, hi⟩

section Pointwise

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- Insert the fixed complex structure into the second tensor slot. -/
def insertJ : Bil E →L[ℝ] Bil E :=
  let J : E →L[ℝ] E :=
    (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ))
    ((ContinuousLinearMap.compL ℝ E E ℝ).flip J)

/-- The tensor operation underlying metric realization. -/
def r (t : Y → Bil E) (y : Y) : Bil E := insertJ (t y)

lemma r_apply (t : Y → Bil E) (y : Y) (u v : E) :
    r t y u v = t y u (Complex.I • v) := rfl

lemma recover (t : Y → Bil E) (y : Y) (u v : E) :
    t y u v = -(r t y u (Complex.I • v)) := by
  rw [r_apply, i_twice, map_neg, neg_neg]

private lemma r_injective {s t : Y → Bil E} (h : r s = r t) : s = t := by
  funext y
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  calc
    s y u v = -(r s y u (Complex.I • v)) := recover s y u v
    _ = -(r t y u (Complex.I • v)) := by rw [h]
    _ = t y u v := (recover t y u v).symm

end Pointwise

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

/-- Extension by zero outside the open chart target leaves all derivatives
on the compact coordinate sets unchanged. -/
def coefficient (q : Y → Bil E) (a : Y) (u v z : E) : ℝ := by
  classical
  exact if z ∈ (chartAt E a).target then twoChart q a z u v else 0

/-- Supremum of the norm of the indicated derivative of a coefficient
difference on the chosen compact coordinate set. -/
def probeValue (q : Y → Bil E) (p : Probe E Y) : ℝ :=
  sSup ((fun z : E =>
    ‖iteratedFDeriv ℝ p.n
      (fun x => coefficient q p.a p.u p.v x - p.center x) z‖) '' p.K)

/-- The compact-open smooth topology in tensor coordinates. We use all
orders, all compact subsets of chart targets and all scalar coefficients.
In finite dimension these include all pairs of basis vectors. Smooth
centers give the translated seminorm balls. -/
abbrev smoothTopology (S : Set (Y → Bil E)) : TopologicalSpace ↥S :=
  TopologicalSpace.induced (fun q : ↥S => probeValue q.val) inferInstance

/-- The differential intertwines the complex structures on each chart
overlap. For the identity map this is complex linearity of chart changes. -/
def RespectsJ (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace ℂ V]
    {M : Type*} [TopologicalSpace M] [ChartedSpace V M] (f : M → M) : Prop :=
  ∀ (a b : M) (z : V),
    z ∈ (chartAt V a).target →
    f ((chartAt V a).symm z) ∈ (chartAt V b).source →
    ∀ v : V, fderiv ℝ (coordinates V f a b) z (Complex.I • v) =
      Complex.I • fderiv ℝ (coordinates V f a b) z v

variable [NormedSpace ℂ E]

private def rotateProbe (p : Probe E Y) : Probe E Y :=
  {p with v := Complex.I • p.v}

private def undoProbe (p : Probe E Y) : Probe E Y :=
  {p with v := -(Complex.I • p.v)}

private lemma rotate_undo (p : Probe E Y) : rotateProbe (undoProbe p) = p := by
  cases p
  simp only [rotateProbe, undoProbe, smul_neg, i_twice, neg_neg]

section ActionCharts

variable {L A : Type*} [Group L] [MulAction L Y]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A]
  [TopologicalSpace L] [ChartedSpace A L]

/-- The complete differential criterion for the imported holomorphic
action, from ConnectedActionPreservesKahlerClass, line 464.
It consists of continuity, joint real smoothness in product charts and
the Cauchy–Riemann equations in each of the two variables. -/
lemma holomorphicAction_iff_charts :
    HolomorphicAction A E L Y ↔
    Continuous (fun q : L × Y => q.1 • q.2) ∧
    ∀ (a : L) (b c : Y) (u : A) (z : E),
      u ∈ (chartAt A a).target → z ∈ (chartAt E b).target →
      (chartAt A a).symm u • (chartAt E b).symm z ∈ (chartAt E c).source →
      let Φ := fun s : A => coordinates E
        (fun y : Y => (chartAt A a).symm s • y) b c
      ContDiffAt ℝ ∞ (fun q : A × E => Φ q.1 q.2) (u,z) ∧
      (∀ v : A, fderiv ℝ (fun s => Φ s z) u (Complex.I • v) =
        Complex.I • fderiv ℝ (fun s => Φ s z) u v) ∧
      ∀ w : E, fderiv ℝ (Φ u) z (Complex.I • w) =
        Complex.I • fderiv ℝ (Φ u) z w := Iff.rfl

/-- Specialize the second partial differential of the joint holomorphic
action at the chart coordinate of the given group element. -/
private lemma action_respectsJ (act : HolomorphicAction A E L Y) (l : L) :
    RespectsJ E (fun y : Y => l • y) := by
  intro a b z hz hb v
  have hinv := (chartAt A l).left_inv (mem_chart_source A l)
  have hsrc : (chartAt A l).symm (chartAt A l l) • (chartAt E a).symm z ∈
      (chartAt E b).source := by
    rw [hinv]
    exact hb
  have hact := (holomorphicAction_iff_charts (A := A) (E := E)
    (L := L) (Y := Y)).mp act
  have h := hact.2 l a b (chartAt A l l) z
    ((chartAt A l).map_source (mem_chart_source A l)) hz hsrc
  have eq := h.2.2 v
  change fderiv ℝ (coordinates E
      (fun y : Y => (chartAt A l).symm (chartAt A l l) • y) a b) z
        (Complex.I • v) =
    Complex.I • fderiv ℝ (coordinates E
      (fun y : Y => (chartAt A l).symm (chartAt A l l) • y) a b) z v at eq
  rw [hinv] at eq
  exact eq

/-- The identity element supplies complex linearity of chart transitions. -/
lemma identityCharts (act : HolomorphicAction A E L Y) :
    RespectsJ E (id : Y → Y) := by
  have he : (fun y : Y => (1 : L) • y) = id := by
    funext y
    exact one_smul L y
  rw [← he]
  exact action_respectsJ act 1

end ActionCharts

variable [IsScalarTower ℝ ℂ E]

/-- Complex linearity of coordinate changes makes the same continuous
linear insertion operator work in every holomorphic chart. -/
private lemma chart_r (c : RespectsJ E (id : Y → Y))
    (t : Y → Bil E) (a : Y) (z : E) (hz : z ∈ (chartAt E a).target) :
    twoChart (r t) a z = insertJ (twoChart t a z) := by
  let b : Y := (chartAt E a).symm z
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hm : chartD a z (Complex.I • v) = Complex.I • chartD a z v :=
    c a b z hz (mem_chart_source E b) v
  change t b (chartD a z u) (Complex.I • chartD a z v) =
    t b (chartD a z u) (chartD a z (Complex.I • v))
  rw [hm]

/-- Compatibility, alternation and positivity give a Riemannian metric.
Its smoothness follows by composing the chart tensor with insertJ. -/
private lemma metric_of_kahler (c : RespectsJ E (id : Y → Y))
    {t : Y → Bil E} (ht : IsKahler t) : r t ∈ RiemannianMetrics E Y := by
  refine ⟨?_, ?_, ?_⟩
  · intro y u v
    change t y u (Complex.I • v) = t y v (Complex.I • u)
    rw [← ht.2.1 y u (Complex.I • v), i_twice, map_neg,
      ht.1.1 y (Complex.I • u) v, neg_neg]
  · intro y v hv
    exact ht.2.2 y v hv
  · intro a z hz
    have hs : ContDiffAt ℝ ∞ (fun x => insertJ (twoChart t a x)) z :=
      smooth_post (D := E) (V := Bil E) (insertJ (E := E))
        (f := twoChart t a) (x := z) (ht.1.2 a z hz).1
    apply hs.congr_of_eventuallyEq
    filter_upwards [(chartAt E a).open_target.mem_nhds hz] with x hx
    rw [chart_r c t a x hx]

/-- Restriction of contraction to the fixed Kähler class with codomain
the smooth Riemannian metrics. -/
def realization (c : RespectsJ E (id : Y → Y))
    (w0 : Y → Bil E) (w : ↥(H0 w0)) : ↥(RiemannianMetrics E Y) :=
  ⟨r w.val, metric_of_kahler c w.property.1⟩

/-- Equality of coefficient functions yields equality of their iterated
derivatives at every order, including order zero. -/
private lemma probe_r (c : RespectsJ E (id : Y → Y))
    (t : Y → Bil E) (p : Probe E Y) :
    probeValue (r t) p = probeValue t (rotateProbe p) := by
  classical
  have he : coefficient (r t) p.a p.u p.v =
      coefficient t p.a p.u (Complex.I • p.v) := by
    funext z
    by_cases hz : z ∈ (chartAt E p.a).target
    · simp only [coefficient, ite_eq_left hz]
      exact congrArg (fun B : Bil E => B p.u p.v) (chart_r c t p.a z hz)
    · simp only [coefficient, ite_eq_right hz]
  unfold probeValue rotateProbe
  rw [he]

/-- The forward and inverse coefficient reindexings establish continuity
in both directions for the smooth topologies. -/
lemma realization_isEmbedding (c : RespectsJ E (id : Y → Y))
    (w0 : Y → Bil E) :
    letI : TopologicalSpace ↥(H0 w0) := smoothTopology (H0 w0)
    letI : TopologicalSpace ↥(RiemannianMetrics E Y) :=
      smoothTopology (RiemannianMetrics E Y)
    Topology.IsEmbedding (realization c w0) := by
  letI : TopologicalSpace ↥(H0 w0) := smoothTopology (H0 w0)
  letI : TopologicalSpace ↥(RiemannianMetrics E Y) :=
    smoothTopology (RiemannianMetrics E Y)
  change Topology.IsEmbedding (realization c w0)
  refine reindexEmbedding
    (fun w : ↥(H0 w0) => probeValue w.val)
    (fun q : ↥(RiemannianMetrics E Y) => probeValue q.val)
    (realization c w0) rotateProbe undoProbe ?_ ?_ ?_
  · intro w η h
    have he : r w.val = r η.val :=
      congrArg (fun m : ↥(RiemannianMetrics E Y) => m.val) h
    exact Subtype.ext (r_injective he)
  · intro w p
    exact probe_r c w.val p
  · intro w p
    change probeValue w.val p = probeValue (r w.val) (undoProbe p)
    rw [probe_r c, rotate_undo]

/-- Evaluate the two pullbacks on arbitrary tangent vectors and commute
the differential with J. -/
lemma r_pull {f : Y → Y} (hf : RespectsJ E f) (t : Y → Bil E) :
    r (pullTwo t f) = pullTwo (r t) f := by
  funext y
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hy := mem_chart_source E y
  have hs : f ((chartAt E y).symm (chartAt E y y)) ∈
      (chartAt E (f y)).source := by
    rw [(chartAt E y).left_inv hy]
    exact mem_chart_source E (f y)
  have hd : tangentLinear E f y (Complex.I • v) =
      Complex.I • tangentLinear E f y v :=
    hf y (f y) (chartAt E y y) ((chartAt E y).map_source hy) hs v
  change t (f y) (tangentLinear E f y u) (tangentLinear E f y (Complex.I • v)) =
    t (f y) (tangentLinear E f y u) (Complex.I • tangentLinear E f y v)
  rw [hd]

section Action

variable {L : Type*} [Group L] [MulAction L Y]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]
  [FiniteDimensional ℂ A] [FiniteDimensional ℂ E]
  [TopologicalSpace L] [ChartedSpace A L]
  [T2Space L] [SecondCountableTopology L] [ConnectedSpace L]
  [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y]
  [LieGroup 𝓘(ℂ,A) ∞ L] [IsManifold 𝓘(ℂ,E) 1 Y]
  [FaithfulSMul L Y]

/-- Class preservation with the actual global one-form witness.
ConnectedActionPreservesKahlerClass.preserveClass, lines 710–742,
uses globalPrimitive for the reference form. The elements admitting a
primitive form a clopen set containing the identity, so connectedness
extends the construction to L. The imported proof uses actionKahler
for the Kähler conditions and pullOneLaw and addOne for the primitive
of an arbitrary representative. Here the complete conclusion of that
theorem is checked, and we use its explicit transported primitive. -/
private lemma pull_mem (act : HolomorphicAction A E L Y)
    (w0 : Y → Bil E) (hw : IsKahler w0) (l : L) (w : ↥(H0 w0)) :
    pullTwo w.val (fun y : Y => l • y) ∈ H0 w0 := by
  let f : Y → Y := fun y => l • y
  have transport :
      ∃ B : Y → E →L[ℝ] ℝ, SmoothOne B ∧
        pullTwo w0 f - w0 = exteriorOne B ∧
        (∀ η ∈ H0 w0, pullTwo η f ∈ H0 w0) ∧
        ∀ (η : Y → Bil E) (α : Y → E →L[ℝ] ℝ),
          SmoothOne α → η - w0 = exteriorOne α →
          SmoothOne (B + pullOne α f) ∧
          pullTwo η f - w0 = exteriorOne (B + pullOne α f) :=
    preserveClass (A := A) (E := E) (G := L) (Y := Y) act w0 hw l
  obtain ⟨B, _, _, hstable, hprimitive⟩ := transport
  have hk : IsKahler (pullTwo w.val f) := (hstable w.val w.property).1
  obtain ⟨α, hα, dα⟩ := w.property.2
  obtain ⟨hs, hd⟩ := hprimitive w.val α hα dα
  exact ⟨hk, B + pullOne α f, hs, hd⟩

/-- Actual pullback on representatives of the fixed Kähler class. -/
def pullRepresentative (act : HolomorphicAction A E L Y)
    (w0 : Y → Bil E) (hw : IsKahler w0) (l : L) (w : ↥(H0 w0)) :
    ↥(H0 w0) :=
  ⟨pullTwo w.val (fun y : Y => l • y), pull_mem act w0 hw l w⟩

/-- Li–Sheng, Lemma 5.26, metric realization step. Take L to be the
connected ambient automorphism group and G its subgroup from the paper.
The first conclusion is the smooth topological embedding. The pointwise
formulas specify the realization and its inverse on the image. The last
conclusion compares actual pullbacks for every member of G and every
representative of the fixed Kähler class. -/
theorem smoothEquivariantEmbedding (act : HolomorphicAction A E L Y)
    (G : Subgroup L) (w0 : Y → Bil E) (hw : IsKahler w0) :
    letI : TopologicalSpace ↥(H0 w0) := smoothTopology (H0 w0)
    letI : TopologicalSpace ↥(RiemannianMetrics E Y) :=
      smoothTopology (RiemannianMetrics E Y)
    let R := realization (identityCharts act) w0
    Topology.IsEmbedding R ∧
    (∀ (w : ↥(H0 w0)) (y : Y) (u v : E),
      (R w).val y u v = w.val y u (Complex.I • v) ∧
      w.val y u v = -((R w).val y u (Complex.I • v))) ∧
    ∀ (g : G) (w : ↥(H0 w0)),
      (pullRepresentative act w0 hw (g : L) w).val =
        pullTwo w.val (fun y : Y => (g : L) • y) ∧
      (R (pullRepresentative act w0 hw (g : L) w)).val =
        pullTwo (R w).val (fun y : Y => (g : L) • y) := by
  letI : TopologicalSpace ↥(H0 w0) := smoothTopology (H0 w0)
  letI : TopologicalSpace ↥(RiemannianMetrics E Y) :=
    smoothTopology (RiemannianMetrics E Y)
  refine ⟨realization_isEmbedding (identityCharts act) w0, ?_, ?_⟩
  · intro w y u v
    exact ⟨rfl, recover w.val y u v⟩
  · intro g w
    exact ⟨rfl, r_pull (action_respectsJ act (g : L)) w.val⟩

end Action

end NzLean.NonlinearHarmonicMetrics.KahlerMetricRealization

end
