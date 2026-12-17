import ComplexFiberBundle.Geometry.HodgeVariation.MarkedFibrationCharts
import ComplexFiberBundle.Geometry.HodgeVariation.FiniteFamilyDomination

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

variable (O : FiniteSlices (ambient hg c δ))

theorem marked_inverse (hφ : ComplexBase.Hol M N φ)
    (h : MarkedCharts hg c δ N O) (hw : SliceFamilies hg c δ O N)
    (T : Parameter) (v : T.Pts → product hg c φ δ)
    (hy : marked hg c δ O T (fun t => (v t).val.1))
    (hu : M.plots T (fun t => (v t).val.2)) :
    relative hg c φ a δ M T ((branchEquiv hg c φ a δ).symm ∘ v) := by
  apply (descend_component hg c φ a hφ δ).2 T v
  let z : T.Pts → ambient hg c δ := fun t => forget hg c δ (v t).val.1
  have hc : Saturated O.maps T z := hy
  apply FinitePlot.saturated_transfer (s := pulledFamilies hg c φ M N δ) O.stable hc
    (fun t => (geometricChart_iff_regular O.stable _).mpr (h.regular (v t).val.1))
    (fun t => O.center_chart (h.cover (v t).val.1))
    (fun t => includeProduct hg c φ δ (v t))
  intro R k hk hz
  exact ⟨M.stable T R _ k hu hk,slice_preserves hg c δ O hw hz⟩

theorem marked_vertical (hs : RelativeCharts hg c φ a δ M)
    (h : MarkedCharts hg c δ N O) :
    VerticalRead (relative hg c φ a δ M) (marked hg c δ O)
      Sigma.fst (fun x => (branchEquiv hg c φ a δ x).val.1) := by
  intro T z u hz hu
  let b : T.Pts → atSource hg c φ a δ u := fun t => (hu t) ▸ (z t).2
  have he : (fun t => (⟨u,b t⟩ : src hg c φ a δ)) = z := by
    apply funext
    intro t
    have hh : (z t).1 = u := hu t
    subst u
    rfl
  have hb := hs.fiber u T b (by rw [he];exact (saturate_subplots _ _).mp hz)
  have hd := (fiberMap_bihol F₀ (Model.representative δ).A (c (φ u)) H e (a u)).1 T b hb
  rw [← he]
  exact (saturate_subplots _ _).mpr (h.fiber (φ u) T _ hd)

theorem marked_forward (hφ : ComplexBase.Hol M N φ) (hs : RelativeCharts hg c φ a δ M)
    (h : MarkedCharts hg c δ N O) (hw : SliceFamilies hg c δ O N)
    (T : Parameter) (v : T.Pts → src hg c φ a δ)
    (hv : relative hg c φ a δ M T v) :
    marked hg c δ O T (fun t => (branchEquiv hg c φ a δ (v t)).val.1) := by
  have hp := relative_fibration hg c φ a δ hs
  have hq := marked_fibration hg c δ O h hw
  have hh : Saturated (relative hg c φ a δ M) T v := (saturate_subplots _ _).mpr hv
  refine (saturate_subplots O.maps (forget hg c δ)).mp
    (comparison_equiv hp hq hφ (branchEquiv hg c φ a δ) (fun _ => rfl)
      (marked_vertical hg c φ a δ O hs h) ?_ hh)
  intro R b hy hu
  exact (saturate_subplots _ _).mpr (marked_inverse hg c φ a δ O hφ h hw R b
    ((saturate_subplots _ _).mp hy) hu)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
