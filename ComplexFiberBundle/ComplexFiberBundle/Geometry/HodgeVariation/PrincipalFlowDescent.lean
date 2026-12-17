import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalOrbitFlow

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

variable {E P S G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace P] [T2Space P]
  [TopologicalSpace S] [CompactSpace S]
  [Group G] [TopologicalSpace G]
  {M L κ η : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- Smooth atlas, including the smoothness of all changes of charts. -/
structure Charts (D H I : Type*) [TopologicalSpace D] [NormedAddCommGroup H]
    [NormedSpace ℝ H] where
  c : I → OpenPartialHomeomorph D H
  cover : ∀ d, ∃ i, d ∈ (c i).source
  change : ∀ i j x, x ∈ (c i).target → (c i).symm x ∈ (c j).source →
    ContDiffAt ℝ ∞ ((c j) ∘ (c i).symm) x

variable (A : Atlas P E S G ι) (D : Charts S M κ) (H : Charts G L η)

/-- Local smooth principal product chart s,g ↦ σ(s)·g. The two inverse laws
make (π, group coordinate) its inverse. -/
structure PrincipalPatch (s : S) where
  V : Set S
  op : IsOpen V
  mem : s ∈ V
  σ : S → P
  ρ : P → G
  projects : ∀ u ∈ V, A.π (σ u) = u
  trivial : ∀ p, A.π p ∈ V → A.R (ρ p) (σ (A.π p)) = p
  inverse : ∀ u ∈ V, ∀ g, ρ (A.R g (σ u)) = g
  cont : ContinuousOn σ V
  contGroup : ContinuousOn ρ (A.π ⁻¹' V)
  smooth : ∀ k j i y z, y ∈ (D.c k).target → z ∈ (H.c j).target →
    (D.c k).symm y ∈ V → A.R ((H.c j).symm z) (σ ((D.c k).symm y)) ∈ (A.c i).source →
    ContDiffAt ℝ ∞ (fun q : M × L => A.c i
      (A.R ((H.c j).symm q.2) (σ ((D.c k).symm q.1)))) (y,z)
  coSmooth : ∀ i j x, x ∈ (A.c i).target → A.π ((A.c i).symm x) ∈ V →
    ρ ((A.c i).symm x) ∈ (H.c j).source →
    ContDiffAt ℝ ∞ (fun y => H.c j (ρ ((A.c i).symm y))) x

/-- Standard right action axioms, free action and smooth local product
trivializations. The real atlas on P includes right translates. -/
structure Principal : Prop where
  joint : Continuous (fun q : G × P => A.R q.1 q.2)
  unit : ∀ p, A.R 1 p = p
  act : ∀ g h p, A.R h (A.R g p) = A.R (g*h) p
  free : ∀ g p, A.R g p = p → g = 1
  projection : ∀ i k x, x ∈ (A.c i).target →
    A.π ((A.c i).symm x) ∈ (D.c k).source →
    ContDiffAt ℝ ∞ (fun y => D.c k (A.π ((A.c i).symm y))) x
  patches : ∀ s, Nonempty (PrincipalPatch A D H s)

variable {A D H} {s : S}

/-- The group coordinate does not leave its chart in a sufficiently small
neighborhood. This rules out discontinuous choices of a chart branch. -/
lemma groupCoordinateNear (C : PrincipalPatch A D H s) {p : P}
    (hp : A.π p ∈ C.V) {j : η} (hj : C.ρ p ∈ (H.c j).source) :
    ∀ᶠ q in 𝓝 p, C.ρ q ∈ (H.c j).source := by
  have hu : A.π ⁻¹' C.V ∈ 𝓝 p := (C.op.preimage A.cπ).mem_nhds hp
  exact (C.contGroup.continuousAt hu).eventually ((H.c j).open_source.eventually_mem hj)

/-- Joint continuity makes every right-action chart computation local. -/
lemma actionNear (h : Principal A D H) {g : G} {p : P} {i : ι}
    (hi : A.R g p ∈ (A.c i).source) :
    ∀ᶠ q : G × P in 𝓝 (g,p), A.R q.1 q.2 ∈ (A.c i).source := by
  exact h.joint.continuousAt.eventually ((A.c i).open_source.eventually_mem hi)

omit [FiniteDimensional ℝ E] [T2Space P] [CompactSpace S] in
lemma liftSmooth (h : Principal A D H) (C : PrincipalPatch A D H s)
    {k : κ} {i : ι} {y : M} (hy : y ∈ (D.c k).target)
    (es : (D.c k).symm y = s) (hi : C.σ s ∈ (A.c i).source) :
    ContDiffAt ℝ ∞ (fun u => A.c i (C.σ ((D.c k).symm u))) y := by
  obtain ⟨j,hj⟩ := H.cover 1
  have sm := C.smooth k j i y (H.c j 1) hy ((H.c j).map_source hj)
    (by rw [es]; exact C.mem) (by rw [(H.c j).left_inv hj,h.unit,es]; exact hi)
  have cc : ContDiffAt ℝ ∞ (fun z : M => (z,H.c j 1)) y := by fun_prop
  simpa [Function.comp_def,(H.c j).left_inv hj,h.unit] using sm.comp y cc

/-- Joint smoothness of the descended isotopy in arbitrary source and target
base charts. -/
def SmoothIsotopy (D : Charts S M κ) (r : ℝ) (φ : ℝ → S → S) : Prop :=
  (∀ s, φ 0 s = s) ∧ (∀ t ∈ Ioo (-r) r, ∀ s, φ (-t) (φ t s) = s) ∧
  ∀ t ∈ Ioo (-r) r, ∀ k j y, y ∈ (D.c k).target →
    φ t ((D.c k).symm y) ∈ (D.c j).source →
    ContDiffAt ℝ ∞ (fun q : ℝ × M => D.c j (φ q.1 ((D.c k).symm q.2))) (t,y)

variable {r : ℝ} {ψ : ℝ → P → P} {φ : ℝ → S → S} {X : ι → E → E}

omit [FiniteDimensional ℝ E] [T2Space P] [CompactSpace S] in
theorem smoothDescent (h : Principal A D H) (hf : BundleFlow A X r ψ φ) :
    SmoothIsotopy D r φ := by
  refine ⟨hf.baseInit,hf.baseInverse,?_⟩
  intro t ht k j y hy hj
  let s := (D.c k).symm y
  obtain ⟨C⟩ := h.patches s
  let p := C.σ s
  obtain ⟨i,V,f,hi,hx,patch,coords⟩ := hf.smooth p
  let x := A.c i p
  have trans := liftSmooth h C (k := k) (i := i) hy rfl hi
  let a := fun q : ℝ × M => (q.1,A.c i (C.σ ((D.c k).symm q.2)))
  have ha : ContDiffAt ℝ ∞ a (t,y) :=
    contDiffAt_fst.prodMk (trans.comp (t,y) (f := Prod.snd) contDiffAt_snd)
  have hV : Ioo (-r) r ×ˢ V ∈ 𝓝 (t,x) :=
    (isOpen_Ioo.prod patch.op).mem_nhds ⟨ht,hx⟩
  have m : ContDiffAt ℝ ∞ (f ∘ a) (t,y) := (patch.sm.contDiffAt hV).comp (t,y) ha
  have eq : A.π ((A.c i).symm (f (t,x))) = φ t s := by
    rw [← (coords t ht x hx).2]
    dsimp only [x,p]
    rw [(A.c i).left_inv hi,C.projects s C.mem]
  have out : A.π ((A.c i).symm (f (t,x))) ∈ (D.c j).source := by rw [eq]; exact hj
  have πsmooth := h.projection i j _ (patch.val (show (t,x) ∈ _ from ⟨ht,hx⟩)) out
  have endSmooth := πsmooth.comp (t,y) (f := f ∘ a) m
  apply endSmooth.congr_of_eventuallyEq
  have hn : ContinuousAt (fun q : ℝ × M => (D.c k).symm q.2) (t,y) :=
    ((D.c k).continuousAt_symm hy).comp continuousAt_snd
  have hs : ContinuousAt (fun q : ℝ × M => C.σ ((D.c k).symm q.2)) (t,y) :=
    (C.cont.continuousAt (C.op.mem_nhds C.mem)).comp (f := fun q : ℝ × M =>
      (D.c k).symm q.2) hn
  filter_upwards [hn.preimage_mem_nhds (C.op.mem_nhds C.mem),
    hs.preimage_mem_nhds ((A.c i).open_source.mem_nhds hi),
    ha.continuousAt.preimage_mem_nhds hV] with q hqV hqi hqa
  have e := (coords q.1 hqa.1 _ hqa.2).2
  dsimp only [a] at e
  rw [(A.c i).left_inv hqi, C.projects _ hqV] at e
  exact congrArg (D.c j) e

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
