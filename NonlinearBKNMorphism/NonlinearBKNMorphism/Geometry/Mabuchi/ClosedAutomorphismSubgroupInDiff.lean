import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Connected.Basic
import NonlinearBKNMorphism.Geometry.HiggsBundles.AlmostHiggsField

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, arXiv:2602.13838v3,
§5, proof of Lemma 5.26, source line 2205.

We formalize the closedness step in the proof of properness. The smooth
mapping topology is given by compact-open coordinate tests for derivatives
of every order. On the compact fiber of the paper this is the smooth
topology. The closedness argument itself does not require compactness.
-/

noncomputable section

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition55
open NzLean.NonlinearHarmonicMetrics.Definition51
open TopologicalSpace Filter
open scoped Manifold Topology ContDiff

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff

universe u

/-- The group of permutations smooth in both directions for the underlying
real manifold, using the real diffeomorphisms of Definition 5.5. -/
def smoothGroup (Y : ComplexManifold.{u}) : Subgroup (Equiv.Perm Y.carrier) where
  carrier := {e | RealDiffeomorphism Y Y e}
  one_mem' := by
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    exact ⟨contMDiff_id, contMDiff_id⟩
  mul_mem' := by
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    intro e f he hf
    change RealDiffeomorphism Y Y e at he
    change RealDiffeomorphism Y Y f at hf
    exact ⟨he.1.comp hf.1, hf.2.comp he.2⟩
  inv_mem' := by
    intro e he
    change RealDiffeomorphism Y Y e at he
    exact ⟨he.2, he.1⟩

abbrev Diffeos (Y : ComplexManifold.{u}) := ↥(smoothGroup Y)

/-- The coordinate expression in fixed input and output charts. -/
def inCharts (Y : ComplexManifold.{u}) (p q : Y.carrier)
    (f : Y.carrier → Y.carrier) (z : Y.model) : Y.model :=
  chartAt Y.model q (f ((chartAt Y.model p).symm z))

/-- A compact-open test also requires the image to stay in the output chart. -/
def ChartTest (Y : ComplexManifold.{u}) (q : Y.carrier) (K : Set Y.carrier)
    {F : Type*} [TopologicalSpace F] (d : Diffeos Y → Y.carrier → F)
    (W : Set (Diffeos Y)) : Prop :=
  ∃ V : Set F, IsOpen V ∧ W =
    {g : Diffeos Y | ∀ z ∈ K, g.val z ∈ (chartAt Y.model q).source ∧ d g z ∈ V}

/-- Subbasic sets of the compact-open C∞ topology in the complex atlas,
using real derivatives. Orders zero and one are displayed separately. -/
def smoothGenerators (Y : ComplexManifold.{u}) : Set (Set (Diffeos Y)) :=
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  {W | ∃ (p q : Y.carrier) (K : Set Y.carrier),
    IsCompact K ∧ K ⊆ (chartAt Y.model p).source ∧
    (ChartTest Y q K
        (fun g z => fderiv ℝ (inCharts Y p q g.val) (chartAt Y.model p z)) W ∨
      ChartTest Y q K (fun g z => chartAt Y.model q (g.val z)) W ∨
      ∃ n : ℕ, ChartTest Y q K
        (fun g z => iteratedFDeriv ℝ (n + 2) (inCharts Y p q g.val)
          (chartAt Y.model p z)) W)}

def smoothTopology (Y : ComplexManifold.{u}) : TopologicalSpace (Diffeos Y) :=
  TopologicalSpace.generateFrom (smoothGenerators Y)

/-- Biholomorphic self-maps inside the real diffeomorphism group. -/
def automorphisms (Y : ComplexManifold.{u}) : Set (Diffeos Y) :=
  {g : Diffeos Y |
    MDifferentiable 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model) (fun x : Y.carrier => g.val x) ∧
    MDifferentiable 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model) (fun x : Y.carrier => g.val.symm x)}

private theorem realDifferentiable (Y : ComplexManifold.{u}) (g : Diffeos Y) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    MDifferentiable 𝓘(ℝ, Y.model) 𝓘(ℝ, Y.model) (fun x : Y.carrier => g.val x) ∧
    MDifferentiable 𝓘(ℝ, Y.model) 𝓘(ℝ, Y.model) (fun x : Y.carrier => g.val.symm x) := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  have h : RealDiffeomorphism Y Y g.val := g.property
  exact ⟨h.1.mdifferentiable (by simp), h.2.mdifferentiable (by simp)⟩

/-- Compose the three differentiable maps on the common coordinate domain. -/
private theorem inChartsDiff {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (Y : ComplexManifold.{u}) [NormedSpace 𝕜 Y.model]
    (p q x : Y.carrier) (f : Y.carrier → Y.carrier)
    (hp : x ∈ (chartAt Y.model p).source)
    (hi : MDifferentiableAt 𝓘(𝕜, Y.model) 𝓘(𝕜, Y.model)
      (fun z : Y.model => (chartAt Y.model p).symm z) (chartAt Y.model p x))
    (hf : MDifferentiableAt 𝓘(𝕜, Y.model) 𝓘(𝕜, Y.model) f x)
    (ho : MDifferentiableAt 𝓘(𝕜, Y.model) 𝓘(𝕜, Y.model)
      (fun y : Y.carrier => chartAt Y.model q y) (f x)) :
    DifferentiableAt 𝕜 (inCharts Y p q f) (chartAt Y.model p x) := by
  have h : MDifferentiableAt 𝓘(𝕜, Y.model) 𝓘(𝕜, Y.model)
      ((fun y : Y.carrier => chartAt Y.model q y) ∘ f)
      ((chartAt Y.model p).symm (chartAt Y.model p x)) := by
    rw [(chartAt Y.model p).left_inv hp]
    exact ho.comp x hf
  exact (h.comp (chartAt Y.model p x) hi).differentiableAt

/-- A holomorphic map has complex-linear real differential in every pair
of admissible complex charts. Multiplication by i represents J. -/
private theorem chartLinear (Y : ComplexManifold.{u})
    (p q x : Y.carrier) (f : Y.carrier → Y.carrier)
    (hp : x ∈ (chartAt Y.model p).source)
    (hq : f x ∈ (chartAt Y.model q).source)
    (hf : MDifferentiableAt 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model) f x) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    ∀ (a : ℂ) (v : Y.model),
      fderiv ℝ (inCharts Y p q f) (chartAt Y.model p x) (a • v) =
        a • fderiv ℝ (inCharts Y p q f) (chartAt Y.model p x) v := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  letI : IsScalarTower ℝ ℂ Y.model :=
    ⟨fun r c v => by
      rw [Algebra.smul_def r c]
      exact mul_smul (algebraMap ℝ ℂ r) c v⟩
  have hi := (chart_differentiable Y p).2 (chartAt Y.model p x)
    ((chartAt Y.model p).map_source hp)
  have ho := (chart_differentiable Y q).1 (f x) hq
  have hc := inChartsDiff (𝕜 := ℂ) Y p q x f hp hi hf ho
  have he : fderiv ℝ (inCharts Y p q f) (chartAt Y.model p x) =
      (fderiv ℂ (inCharts Y p q f) (chartAt Y.model p x)).restrictScalars ℝ :=
    (hc.hasFDerivAt.restrictScalars ℝ).fderiv
  refine fun a v => ?_
  rw [he]
  exact (fderiv ℂ (inCharts Y p q f) (chartAt Y.model p x)).map_smul a v

/-- A complex-linear real derivative supplies a complex Fréchet derivative
with precisely the same remainder estimate. -/
private theorem differentiableOfComplexLinear {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    {f : E → E} {x : E} (hr : DifferentiableAt ℝ f x)
    (h : ∀ (a : ℂ) (v : E), fderiv ℝ f x (a • v) = a • fderiv ℝ f x v) :
    DifferentiableAt ℂ f x := by
  let L : E →L[ℂ] E :=
    { toFun := fun v => fderiv ℝ f x v
      map_add' := fun v w => (fderiv ℝ f x).map_add v w
      map_smul' := fun a v => h a v
      cont := (fderiv ℝ f x).continuous }
  have hL : HasFDerivAt f L x := by
    have hR := hr.hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hR ⊢
    exact hR
  exact hL.differentiableAt

/-- The differential written in the preferred charts at x and f x. -/
private def centerD (Y : ComplexManifold.{u}) (f : Y.carrier → Y.carrier)
    (x : Y.carrier) (v : Y.model) : Y.model :=
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  fderiv ℝ (inCharts Y x (f x) f) (chartAt Y.model x x) v

/-- Identification with the manifold differential and the pointwise
complex-linearity criterion for holomorphicity. -/
private theorem centerFacts (Y : ComplexManifold.{u})
    (f : Y.carrier → Y.carrier) (x : Y.carrier)
    (h :
      letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
      MDifferentiableAt 𝓘(ℝ, Y.model) 𝓘(ℝ, Y.model) f x) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    (∀ v : Y.model, (mfderiv 𝓘(ℝ, Y.model) 𝓘(ℝ, Y.model) f x v : Y.model) =
      centerD Y f x v) ∧
    (MDifferentiableAt 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model) f x ↔
      ∀ (a : ℂ) (v : Y.model), centerD Y f x (a • v) = a • centerD Y f x v) := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  have hf : MDifferentiableAt 𝓘(ℝ, Y.model) 𝓘(ℝ, Y.model) f x := h
  have hp := mem_chart_source Y.model x
  have hq := mem_chart_source Y.model (f x)
  have hi := (chart_differentiable Y x).2 (chartAt Y.model x x)
    ((chartAt Y.model x).map_source hp)
  have ho := (chart_differentiable Y (f x)).1 (f x) hq
  have hr := inChartsDiff (𝕜 := ℝ) Y x (f x) x f hp
    (real_differentiable_of_complex hi) hf (real_differentiable_of_complex ho)
  have hcont : ContinuousAt f x := hf.continuousAt
  have hd : HasMFDerivAt 𝓘(ℝ, Y.model) 𝓘(ℝ, Y.model) f x
      (fderiv ℝ (inCharts Y x (f x) f) (chartAt Y.model x x)) :=
    ⟨hcont, hr.hasFDerivAt.hasFDerivWithinAt⟩
  refine ⟨fun v => DFunLike.congr_fun hd.mfderiv v, ?_⟩
  constructor
  · intro hc
    exact chartLinear Y x (f x) x f hp hq hc
  · intro hl
    have hc := differentiableOfComplexLinear hr hl
    exact ⟨hf.1, hc.differentiableWithinAt⟩

/-- Apply the derivative left-inverse lemma from Definition 5.1 in both
orders. The inverse of the resulting complex-linear bijection is complex linear. -/
theorem holomorphic_inverse (Y : ComplexManifold.{u}) (g : Diffeos Y)
    (hg : MDifferentiable 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model)
      (fun z : Y.carrier => g.val z)) :
    MDifferentiable 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model)
      (fun z : Y.carrier => g.val.symm z) := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  obtain ⟨r, s⟩ := realDifferentiable Y g
  intro y
  let x : Y.carrier := g.val.symm y
  obtain ⟨df, cf⟩ := centerFacts Y g.val x (r x)
  obtain ⟨dk, ck⟩ := centerFacts Y g.val.symm y (s y)
  -- Express both tangent maps as functions on the common coordinate model.
  let A : Y.model → Y.model := fun v =>
    (mfderiv 𝓘(ℝ, Y.model) 𝓘(ℝ, Y.model) g.val x v : Y.model)
  let B : Y.model → Y.model := fun v =>
    (mfderiv 𝓘(ℝ, Y.model) 𝓘(ℝ, Y.model) g.val.symm y v : Y.model)
  have hA : A = centerD Y g.val x := by
    funext v
    exact df v
  have hB : B = centerD Y g.val.symm y := by
    funext v
    exact dk v
  have left : Function.LeftInverse B A := by
    intro v
    exact derivative_left_inverse (𝕜 := ℝ) (E := Y.model) (F := Y.model)
      (g := fun z : Y.carrier => g.val z)
      (k := fun z : Y.carrier => g.val.symm z)
      (x := x) (y := y) (r x) (s y) (g.val.apply_symm_apply y)
      (Filter.Eventually.of_forall (fun z => g.val.symm_apply_apply z)) v
  have right : Function.LeftInverse A B := by
    intro v
    exact derivative_left_inverse (𝕜 := ℝ) (E := Y.model) (F := Y.model)
      (g := fun z : Y.carrier => g.val.symm z)
      (k := fun z : Y.carrier => g.val z)
      (x := y) (y := x) (s y) (r x) rfl
      (Filter.Eventually.of_forall (fun z => g.val.apply_symm_apply z)) v
  rw [hA, hB] at left right
  apply ck.mpr
  intro a v
  apply left.injective
  rw [right (a • v), cf.mp (hg x) a (centerD Y g.val.symm y v), right v]

/-- A failure of holomorphicity gives a point and a failed scalar-linearity
equation. In fixed charts this inequality persists in a subbasic open set.
This is the complement formulation of the intersection of closed conditions. -/
theorem isClosed_automorphisms (Y : ComplexManifold.{u}) :
    letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
    IsClosed (automorphisms Y) := by
  letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
  intro g hg
  have hnot : ¬ ∀ x : Y.carrier,
      MDifferentiableAt 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model) (fun z : Y.carrier => g.val z) x := by
    intro h
    exact hg ⟨h, holomorphic_inverse Y g h⟩
  obtain ⟨x, hx⟩ := not_forall.mp hnot
  have hr := (realDifferentiable Y g).1 x
  obtain ⟨_, hc⟩ := centerFacts Y g.val x hr
  obtain ⟨a, ha⟩ := not_forall.mp (mt hc.mpr hx)
  obtain ⟨v, hv⟩ := not_forall.mp ha
  let U : Set (Y.model →L[ℝ] Y.model) := {L | L (a • v) ≠ a • L v}
  have hu : IsOpen U := by
    have h₁ : Continuous (fun L : Y.model →L[ℝ] Y.model => L (a • v)) := by
      fun_prop
    have h₂ : Continuous (fun L : Y.model →L[ℝ] Y.model => a • L v) := by
      fun_prop
    exact (isClosed_eq h₁ h₂).isOpen_compl
  let W : Set (Diffeos Y) :=
    {k : Diffeos Y | ∀ z ∈ ({x} : Set Y.carrier),
      k.val z ∈ (chartAt Y.model (g.val x)).source ∧
      fderiv ℝ (inCharts Y x (g.val x) k.val) (chartAt Y.model x z) ∈ U}
  have hw : W ∈ smoothGenerators Y := by
    refine ⟨x, g.val x, {x}, isCompact_singleton, ?_, Or.inl ⟨U, hu, rfl⟩⟩
    exact Set.singleton_subset_iff.mpr (mem_chart_source Y.model x)
  have how : IsOpen W := isOpen_generateFrom_of_mem hw
  have hgw : g ∈ W := by
    intro z hz
    have hz' : z = x := Set.mem_singleton_iff.mp hz
    subst z
    exact ⟨mem_chart_source Y.model (g.val x), hv⟩
  refine Filter.mem_of_superset (how.mem_nhds hgw) ?_
  intro k hk hkAut
  obtain ⟨hq, hfail⟩ := hk x (Set.mem_singleton x)
  exact hfail (chartLinear Y x (g.val x) x k.val
    (mem_chart_source Y.model x) hq (hkAut.1 x) a v)

/-- The identity as a point of the biholomorphic locus. -/
def autIdentity (Y : ComplexManifold.{u}) : ↥(automorphisms Y) :=
  ⟨1, by exact ⟨mdifferentiable_id, mdifferentiable_id⟩⟩

/-- Aut₀(Y), with connectedness taken in the subspace of automorphisms. -/
def autZero (Y : ComplexManifold.{u}) : Set (Diffeos Y) :=
  letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
  (Subtype.val : ↥(automorphisms Y) → Diffeos Y) '' connectedComponent (autIdentity Y)

/-- Transitivity of closedness for a closed subspace and a closed subset
of that subspace. -/
private theorem closedSubtypeImage {X : Type*} [TopologicalSpace X]
    (A : Set X) (hA : IsClosed A) (B : Set A) (hB : IsClosed B) :
    IsClosed ((Subtype.val : A → X) '' B) := by
  obtain ⟨C, hC, he⟩ : ∃ C : Set X, IsClosed C ∧ (Subtype.val : A → X) ⁻¹' C = B :=
    isClosed_induced_iff.mp hB
  have hi : (Subtype.val : A → X) '' B = A ∩ C := by
    rw [← he]
    apply Set.ext
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hc⟩
      exact ⟨⟨x, hx⟩, hc, rfl⟩
  rw [hi]
  exact hA.inter hC

/-- The identity component is closed in Aut(Y) by closedness of connected
components, which follows from connectedness of their closures. -/
theorem isClosed_autZero (Y : ComplexManifold.{u}) :
    letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
    IsClosed (autZero Y) := by
  letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
  have hc : IsClosed (connectedComponent (autIdentity Y)) := by
    apply isClosed_connectedComponent
  exact closedSubtypeImage (automorphisms Y) (isClosed_automorphisms Y)
    (connectedComponent (autIdentity Y)) hc

/-- The closed subgroup G of Aut₀(Y) is closed in the smooth diffeomorphism
group. The relative closedness hypothesis uses the actual subtype topology.
This is the closedness assertion used in the proof of Lemma 5.26. -/
theorem isClosed_in_diff (Y : ComplexManifold.{u}) (G : Subgroup (Diffeos Y))
    (hG : (G : Set (Diffeos Y)) ⊆ autZero Y)
    (hclosed :
      letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
      IsClosed ((Subtype.val : ↥(autZero Y) → Diffeos Y) ⁻¹' (G : Set (Diffeos Y)))) :
    letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
    IsClosed (G : Set (Diffeos Y)) := by
  letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
  have h := closedSubtypeImage (autZero Y) (isClosed_autZero Y)
    ((Subtype.val : ↥(autZero Y) → Diffeos Y) ⁻¹' (G : Set (Diffeos Y))) hclosed
  have he : (Subtype.val : ↥(autZero Y) → Diffeos Y) ''
      ((Subtype.val : ↥(autZero Y) → Diffeos Y) ⁻¹' (G : Set (Diffeos Y))) =
      (G : Set (Diffeos Y)) := by
    apply Set.ext
    intro g
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact hk
    · intro hg
      exact ⟨⟨g, hG hg⟩, hg, rfl⟩
  rw [he] at h
  exact h

end NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff

end