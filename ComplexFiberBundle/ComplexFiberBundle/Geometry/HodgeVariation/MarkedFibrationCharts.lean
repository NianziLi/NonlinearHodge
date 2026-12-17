import ComplexFiberBundle.Geometry.HodgeVariation.ChartGraphEquivalence
import ComplexFiberBundle.Geometry.HodgeVariation.FiniteSlices
import ComplexFiberBundle.Geometry.HodgeVariation.PullbackDescentCriterion

noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
open DeRhamCharts Marked JointReal Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l
variable {S G Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    (hg : ComplexSemisimple H e) (c : B → ι → OpenPartialHomeomorph S ℂ)
    (φ : U → B) (a : ∀ t, Y t ≃ₜ S)
    {M : ComplexBase U} {N : ComplexBase B}
    (δ : Model.Index.{u,v,w} D hg)

local notation "F₀" => (ℂ × Z)

abbrev relative (M : ComplexBase U) : Plots (src hg c φ a δ) :=
  inducedPlots (Saturated (sourceFamilies hg c φ a M δ)) (includeSource hg c φ a δ)

abbrev markedFamilies (N : ComplexBase B) : Plots (ambient hg c δ) :=
  families F₀ (X := fun _ => S) (V := fun _ => (Model.representative δ).Total)
    (fun _ => (Model.representative δ).A) c H e N

abbrev relativeFiber (u : U) : Plots (atSource hg c φ a δ u) :=
  fiberPlots F₀ (moved hg a δ u).A (markedCurveCharts (a u) (c (φ u))) H e

abbrev markedFiber (b : B) : Plots (atTarget hg c δ b) :=
  fiberPlots F₀ (Model.representative δ).A (c b) H e

abbrev marked (O : FiniteSlices (ambient hg c δ)) : Plots (dst hg c δ) :=
  inducedPlots (Saturated O.maps) (forget hg c δ)

structure RelativeCharts (M : ComplexBase U) : Prop where
  atlas : ∀ z, ∃ C : GeometricChart (relative hg c φ a δ M), z ∈ range C.c
  sections : ChartSections (relative hg c φ a δ M) Sigma.fst M
  fiber : ∀ (u : U) (T : Parameter) (b : T.Pts → atSource hg c φ a δ u),
    relative hg c φ a δ M T (fun t => ⟨u,b t⟩) → relativeFiber hg c φ a δ u T b

structure MarkedCharts (N : ComplexBase B) (O : FiniteSlices (ambient hg c δ)) : Prop where
  cover : ∀ z, ∃ i, O.label i 0 = forget hg c δ z
  op : PlotOpen O.maps (range (forget hg c δ))
  regular : ∀ z, RegularPoint (Saturated O.maps) (forget hg c δ z)
  sections : ChartSections (marked hg c δ O) Sigma.fst N
  fiber : ∀ (b : B) (T : Parameter) (v : T.Pts → atTarget hg c δ b),
    markedFiber hg c δ b T v → marked hg c δ O T (fun t => ⟨b,v t⟩)

omit [TopologicalSpace B] in
theorem relative_fibration (h : RelativeCharts hg c φ a δ M) :
    ChartFibration (relative hg c φ a δ M) Sigma.fst M := by
  refine ⟨stable_subplots _ _,h.atlas,?_,h.sections⟩
  intro T v hv
  have hu := (saturate_subplots _ _).mp hv
  exact descend_base (r := sourceFamilies hg c φ a M δ) Sigma.fst
    (fun _ _ h => h.1) hu

omit [TopologicalSpace B] in
theorem forget_injective : Function.Injective (forget hg c δ) := by
  rintro ⟨b,v⟩ ⟨b',v'⟩ h
  have hbb : b = b' := congrArg Sigma.fst h
  subst b'
  have hv : v.val = v'.val := eq_of_heq (Sigma.mk.inj h).2
  rw [Subtype.ext hv]

variable (O : FiniteSlices (ambient hg c δ))

def SliceFamilies (N : ComplexBase B) : Prop :=
  ∀ i, markedFamilies hg c δ N (O.dom i) (O.w i)

theorem slice_preserves (hw : SliceFamilies hg c δ O N) {T : Parameter}
    {v : T.Pts → ambient hg c δ} (hv : O.maps T v) : markedFamilies hg c δ N T v :=
  O.transfer (families_stable F₀ (X := fun _ => S)
    (V := fun _ => (Model.representative δ).Total) (fun _ => (Model.representative δ).A)
    c H e N) hw hv

theorem marked_fibration (h : MarkedCharts hg c δ N O) (hw : SliceFamilies hg c δ O N) :
    ChartFibration (marked hg c δ O) Sigma.fst N := by
  refine ⟨stable_subplots _ _,fun z => regular_subplots O.maps (forget_injective hg c δ)
    h.op z (h.regular z),?_,h.sections⟩
  intro T v hv
  have hu := (saturate_subplots _ _).mp hv
  exact descend_base (r := O.maps) Sigma.fst
    (fun _ _ h => (slice_preserves hg c δ O hw h).1) hu

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
