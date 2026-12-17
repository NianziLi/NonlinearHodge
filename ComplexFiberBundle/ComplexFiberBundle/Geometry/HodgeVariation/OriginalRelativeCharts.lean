import ComplexFiberBundle.Geometry.HodgeVariation.MarkedOriginalComparison
import ComplexFiberBundle.Geometry.HodgeVariation.CenterChartSections

noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
open DeRhamCharts Marked JointReal Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l
variable {S G Z κ η ι μ : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    (hg : ComplexSemisimple H e) (c : B → ι → OpenPartialHomeomorph S ℂ)
    (φ : U → B) (a : ∀ t, Y t ≃ₜ S)
    {M : ComplexBase U} {N : ComplexBase B}
    (d : ∀ t, μ → OpenPartialHomeomorph (Y t) ℂ)
    (h : Rechart.Change (X := Y) M d (fun t => markedCurveCharts (a t) (c (φ t))))

local notation "F₀" => (ℂ × Z)

variable (δ : Model.Index.{u,v,w} D hg)

abbrev originalBranch (M : ComplexBase U) : Plots (original hg a d δ) :=
  smoothPlots F₀ (X := Y) (V := fun t => (moved hg a δ t).Total)
    (fun t => (moved hg a δ t).A) d H e M

/-- The relative Dolbeault fibration in the original curve atlas.
No Teichmüller coordinates or marked comparison occur in these tests. -/
structure OriginalFibration (M : ComplexBase U) : Prop where
  atlas : ∀ z, ∃ C : GeometricChart (originalBranch hg a d δ M), z ∈ range C.c
  sections : ChartSections (originalBranch hg a d δ M) Sigma.fst M
  fiber : ∀ (t : U) (T : Parameter) (b : T.Pts → originalFiber hg a d t δ),
    originalBranch hg a d δ M T (fun x => ⟨t,b x⟩) →
      fiberPlots F₀ (moved hg a δ t).A (d t) H e T b

omit [TopologicalSpace B] in
theorem original_relative (hs : OriginalFibration hg a d δ M)
    (h : Rechart.Change (X := Y) M d (fun t => markedCurveCharts (a t) (c (φ t)))) :
    RelativeCharts hg c φ a δ M := by
  let r := originalBranch hg a d δ M
  let s := relative hg c φ a δ M
  let J := rechartBranch hg c φ a d h δ
  have hr : ParamStable r := stable_subplots _ _
  have ht : ParamStable s := stable_subplots _ _
  have h₁ : ∀ T v, r T v → s T (fun t => J (v t)) :=
    h.regular_hol F₀ (V := fun t => (moved hg a δ t).Total)
      (fun t => (moved hg a δ t).A) H e
  have h₂ : ∀ T v, s T v → r T (fun t => J.symm (v t)) :=
    h.symm.regular_hol F₀ (V := fun t => (moved hg a δ t).Total)
      (fun t => (moved hg a δ t).A) H e
  have he : ∀ T v, Saturated r T v → Saturated s T (fun t => J (v t)) :=
    fun T v hq => hq.mapWith (fun _ => J) (fun Q _ _ => h₁ Q)
  refine ⟨?_,?_,?_⟩
  · intro z
    apply (geometricChart_iff_regular ht z).mpr
    have hz := (geometricChart_iff_regular hr _).mp (hs.atlas (J.symm z))
    have hf : ∀ T v, Saturated s T v → Saturated r T (fun t => J.symm (v t)) :=
      fun T v hq => hq.mapWith (fun _ => J.symm) (fun Q _ _ => h₂ Q)
    simpa only [Equiv.apply_symm_apply] using RegularPoint.transfer J he hf hz
  · intro z
    obtain ⟨W,hW,hz,σ,heq,hb,ha⟩ := hs.sections (J.symm z)
    refine ⟨W,hW,hz,J ∘ σ,?_,hb,fun T a hv => he T _ (ha T a hv)⟩
    exact (congrArg J heq).trans (J.apply_symm_apply z)
  · intro t T b hb
    let K := h.goodFiber F₀ (moved hg a δ t).A H e
    have hz := hs.fiber t T (K.symm ∘ b) (h₂ T _ hb)
    have hu := h.good_map F₀ (moved hg a δ t).A H e T _ hz
    change relativeFiber hg c φ a δ t T (fun x => K (K.symm (b x))) at hu
    simpa only [Equiv.apply_symm_apply] using hu

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
