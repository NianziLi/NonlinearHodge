import ComplexFiberBundle.Geometry.HodgeVariation.ModelComponentDescent
import ComplexFiberBundle.Geometry.HodgeVariation.ChartGraphEquivalence
import ComplexFiberBundle.Geometry.HodgeVariation.FiniteSlices
import ComplexFiberBundle.Geometry.HodgeVariation.PullbackDescentCriterion

noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.Representatives
open DeRhamCharts Marked JointReal Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l
variable {S G Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    (hg : ComplexSemisimple H e) (c : B → ι → OpenPartialHomeomorph S ℂ)
    (φ : U → B) (a : ∀ t, Y t ≃ₜ S)
    {M : ComplexBase U} {N : ComplexBase B}
    (P : Model.{u,v,w} D H)

local notation "F₀" => (ℂ × Z)

abbrev relative (M : ComplexBase U) : Plots (src hg c φ a P) :=
  inducedPlots (Saturated (sourceFamilies hg c φ a M P)) (includeSource hg c φ a P)

abbrev markedFamilies (N : ComplexBase B) : Plots (ambient hg c P) :=
  families F₀ (X := fun _ => S) (V := fun _ => (onModel hg P).Total)
    (fun _ => (onModel hg P).A) c H e N

abbrev relativeFiber (u : U) : Plots (atSource hg c φ a P u) :=
  fiberPlots F₀ (moved hg a P u).A (markedCurveCharts (a u) (c (φ u))) H e

abbrev markedFiber (b : B) : Plots (atTarget hg c P b) :=
  fiberPlots F₀ (onModel hg P).A (c b) H e

abbrev marked (O : FiniteSlices (ambient hg c P)) : Plots (dst hg c P) :=
  inducedPlots (Saturated O.maps) (forget hg c P)

structure RelativeCharts (M : ComplexBase U) : Prop where
  atlas : ∀ z, ∃ C : GeometricChart (relative hg c φ a P M), z ∈ range C.c
  sections : ChartSections (relative hg c φ a P M) Sigma.fst M
  fiber : ∀ (u : U) (T : Parameter) (b : T.Pts → atSource hg c φ a P u),
    relative hg c φ a P M T (fun t => ⟨u,b t⟩) → relativeFiber hg c φ a P u T b

structure MarkedCharts (N : ComplexBase B) (O : FiniteSlices (ambient hg c P)) : Prop where
  cover : ∀ z, ∃ i, O.label i 0 = forget hg c P z
  op : PlotOpen O.maps (range (forget hg c P))
  regular : ∀ z, RegularPoint (Saturated O.maps) (forget hg c P z)
  sections : ChartSections (marked hg c P O) Sigma.fst N
  fiber : ∀ (b : B) (T : Parameter) (v : T.Pts → atTarget hg c P b),
    markedFiber hg c P b T v → marked hg c P O T (fun t => ⟨b,v t⟩)

omit [TopologicalSpace B] in
theorem relative_fibration (h : RelativeCharts hg c φ a P M) :
    ChartFibration (relative hg c φ a P M) Sigma.fst M := by
  refine ⟨stable_subplots _ _,h.atlas,?_,h.sections⟩
  intro T v hv
  have hu := (saturate_subplots _ _).mp hv
  exact AllModels.descend_base (r := sourceFamilies hg c φ a M P) Sigma.fst
    (fun _ _ h => h.1) hu

omit [TopologicalSpace B] in
theorem forget_injective : Function.Injective (forget hg c P) := by
  rintro ⟨b,v⟩ ⟨b',v'⟩ h
  have hbb : b = b' := congrArg Sigma.fst h
  subst b'
  have hv : v.val = v'.val := eq_of_heq (Sigma.mk.inj h).2
  rw [Subtype.ext hv]

variable (O : FiniteSlices (ambient hg c P))

def SliceFamilies (N : ComplexBase B) : Prop :=
  ∀ i, markedFamilies hg c P N (O.dom i) (O.w i)

theorem slice_preserves (hw : SliceFamilies hg c P O N) {T : Parameter}
    {v : T.Pts → ambient hg c P} (hv : O.maps T v) : markedFamilies hg c P N T v :=
  O.transfer (families_stable F₀ (X := fun _ => S)
    (V := fun _ => (onModel hg P).Total) (fun _ => (onModel hg P).A)
    c H e N) hw hv

theorem marked_fibration (h : MarkedCharts hg c P N O) (hw : SliceFamilies hg c P O N) :
    ChartFibration (marked hg c P O) Sigma.fst N := by
  refine ⟨stable_subplots _ _,fun z => regular_subplots O.maps (forget_injective hg c P)
    h.op z (h.regular z),?_,h.sections⟩
  intro T v hv
  have hu := (saturate_subplots _ _).mp hv
  exact AllModels.descend_base (r := O.maps) Sigma.fst
    (fun _ _ h => (slice_preserves hg c P O hw h).1) hu

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.Representatives
end
