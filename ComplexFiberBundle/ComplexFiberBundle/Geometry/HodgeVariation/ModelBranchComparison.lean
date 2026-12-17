import ComplexFiberBundle.Geometry.HodgeVariation.ModelFibrationCharts
import ComplexFiberBundle.Geometry.HodgeVariation.FiniteFamilyDomination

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

variable (O : FiniteSlices (ambient hg c P))

theorem marked_inverse (hφ : ComplexBase.Hol M N φ)
    (h : MarkedCharts hg c P N O) (hw : SliceFamilies hg c P O N)
    (T : Parameter) (v : T.Pts → product hg c φ P)
    (hy : marked hg c P O T (fun t => (v t).val.1))
    (hu : M.plots T (fun t => (v t).val.2)) :
    relative hg c φ a P M T ((branchEquiv hg c φ a P).symm ∘ v) := by
  apply (descend_component hg c φ a hφ P).2 T v
  let z : T.Pts → ambient hg c P := fun t => forget hg c P (v t).val.1
  have hc : Saturated O.maps T z := hy
  apply FinitePlot.saturated_transfer (s := pulledFamilies hg c φ M N P) O.stable hc
    (fun t => (geometricChart_iff_regular O.stable _).mpr (h.regular (v t).val.1))
    (fun t => O.center_chart (h.cover (v t).val.1))
    (fun t => includeProduct hg c φ P (v t))
  intro R k hk hz
  exact ⟨M.stable T R _ k hu hk,slice_preserves hg c P O hw hz⟩

theorem marked_vertical (hs : RelativeCharts hg c φ a P M)
    (h : MarkedCharts hg c P N O) :
    VerticalRead (relative hg c φ a P M) (marked hg c P O)
      Sigma.fst (fun x => (branchEquiv hg c φ a P x).val.1) := by
  intro T z u hz hu
  let b : T.Pts → atSource hg c φ a P u := fun t => (hu t) ▸ (z t).2
  have he : (fun t => (⟨u,b t⟩ : src hg c φ a P)) = z := by
    apply funext
    intro t
    have hh : (z t).1 = u := hu t
    subst u
    rfl
  have hb := hs.fiber u T b (by rw [he];exact (saturate_subplots _ _).mp hz)
  have hd := (fiberMap_bihol F₀ (onModel hg P).A (c (φ u)) H e (a u)).1 T b hb
  rw [← he]
  exact (saturate_subplots _ _).mpr (h.fiber (φ u) T _ hd)

theorem marked_forward (hφ : ComplexBase.Hol M N φ) (hs : RelativeCharts hg c φ a P M)
    (h : MarkedCharts hg c P N O) (hw : SliceFamilies hg c P O N)
    (T : Parameter) (v : T.Pts → src hg c φ a P)
    (hv : relative hg c φ a P M T v) :
    marked hg c P O T (fun t => (branchEquiv hg c φ a P (v t)).val.1) := by
  have hp := relative_fibration hg c φ a P hs
  have hq := marked_fibration hg c P O h hw
  have hh : Saturated (relative hg c φ a P M) T v := (saturate_subplots _ _).mpr hv
  refine (saturate_subplots O.maps (forget hg c P)).mp
    (comparison_equiv hp hq hφ (branchEquiv hg c φ a P) (fun _ => rfl)
      (marked_vertical hg c φ a P O hs h) ?_ hh)
  intro R b hy hu
  exact (saturate_subplots _ _).mpr (marked_inverse hg c φ a P O hφ h hw R b
    ((saturate_subplots _ _).mp hy) hu)


/-- With the chosen actual model the relative quotient identifies,
in both directions on analytic plots, with the base change of the
marked chart quotient. The base coordinate is retained throughout. -/
theorem branch_bihol (hφ : ComplexBase.Hol M N φ) (hs : RelativeCharts hg c φ a P M)
    (h : MarkedCharts hg c P N O) (hw : SliceFamilies hg c P O N) :
    let j := branchEquiv hg c φ a P
    ∀ T v, relative hg c φ a P M T v ↔
      M.plots T (fun t => (j (v t)).val.2) ∧
      marked hg c P O T (fun t => (j (v t)).val.1) := by
  intro j T v
  constructor
  · intro hv
    exact ⟨(relative_fibration hg c φ a P hs).base T v ((saturate_subplots _ _).mpr hv),
      marked_forward hg c φ a P O hφ hs h hw T v hv⟩
  · rintro ⟨hu,hy⟩
    have hh := marked_inverse hg c φ a P O hφ h hw T (j ∘ v) hy hu
    have he : (branchEquiv hg c φ a P).symm ∘ (j ∘ v) = v :=
      funext fun t => j.symm_apply_apply (v t)
    rw [he] at hh
    exact hh

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.Representatives
end
