import ComplexFiberBundle.Geometry.HodgeVariation.ModelCenterComparison

noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open DeRhamCharts Marked Marked.FamilyParam JointReal Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open private pin_hol pin_mem from ComplexFiberBundle.Geometry.HodgeVariation.AnalyticParameters

/-- Restrict an injective uniformizer and its actual family simultaneously.
A saturated plot with value at its center then admits a genuine family
on an open neighborhood in its own parameter space. -/
theorem JointReal.FiniteSlices.lift_at_center {X : Type*} (O : FiniteSlices X)
    (ho : O.OverlapHol) (i : O.I) (hi : ∃ W ∈ 𝓝 (O.center i), InjOn (O.w i) W)
    {r : Plots X} (hr : ParamStable r) (hf : O.CenterFamilies r)
    (T : Parameter) (q : T.Pts → X) (hq : Saturated O.maps T q)
    (x : T.Pts) (e : O.label i 0 = q x) :
    ∃ W : Set T.Pts, ∃ hW : IsOpen W, x ∈ W ∧
      r (paramPart T W hW) (fun t => q (pin T W hW t)) := by
  obtain ⟨V,hV,hV'⟩ := hi
  obtain ⟨U,hu,hu₀,_,hu'⟩ := hf i
  let P := O.dom i
  have hm : {z : P.Pts | z.val ∈ U} ∈ 𝓝 (O.center i) :=
    continuous_subtype_val.continuousAt.eventually (hu.eventually_mem hu₀)
  obtain ⟨B,hB,hb,hp⟩ := _root_.mem_nhds_iff.mp (inter_mem hV hm)
  have hinj : InjOn (O.w i) B := hV'.mono (hB.trans inter_subset_left)
  let D := paramPart P B hb
  let c := O.w i ∘ pin P B hb
  have hci : Function.Injective c := by
    intro a b hab
    exact Subtype.ext (congrArg (fun t : P.Pts => t.val)
      (hinj (pin_mem P B hb a) (pin_mem P B hb b) hab))
  have hop : PlotOpen O.maps (range c) := by
    have he : range c = O.w i '' B := by
      ext z
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨_,pin_mem P B hb y,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨⟨y.val,y,hy,rfl⟩,rfl⟩
    rw [he]
    exact (O.chart i).open_restriction B hb
  let W := q ⁻¹' range c
  have hW : IsOpen W := saturated_preimage_open hop hq
  let R := paramPart T W hW
  have hx : x ∈ W := ⟨⟨0,O.center i,hp,rfl⟩,e⟩
  have ha : ∀ y : R.Pts, ∃ p : D.Pts, c p = q (pin T W hW y) :=
    fun y => pin_mem T W hW y
  choose a ea using ha
  have hg : ParamHol R D a := by
    apply coordinates_of_saturated O.stable hci hop (O.read_restriction ho i B hb hinj)
    rw [funext ea]
    exact Descent.stable O.maps _ _ _ _ hq (pin_hol T W hW)
  let j : D.Pts → (openParam U hu).Pts :=
    fun z => ⟨z.val,(hB (pin_mem P B hb z)).2⟩
  have hj : ParamHol D (openParam U hu) j :=
    ⟨continuous_subtype_val.subtype_mk _,fun z =>
      ⟨id,Eventually.of_forall fun _ => differentiableAt_id,Eventually.of_forall fun _ => rfl⟩⟩
  refine ⟨W,hW,hx,?_⟩
  rw [← funext ea]
  exact hr _ _ _ (fun z => j (a z)) hu' (ParamHol.comp (l := j) (k := a) hj hg)

namespace BundleTypes.Representatives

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
    (O : FiniteSlices.{l} (ambient hg c P))

theorem marked_plot_lift (h : CenterCharts hg c P O N)
    (T : Parameter) (q : T.Pts → dst hg c P) (hq : marked hg c P O T q) (x : T.Pts) :
    ∃ W : Set T.Pts, ∃ hW : IsOpen W, x ∈ W ∧
      markedFamilies hg c P N (paramPart T W hW)
        (fun t => forget hg c P (q (pin T W hW t))) := by
  obtain ⟨i,he,_,hi,_⟩ := marked_center hg c P O h (q x)
  exact O.lift_at_center h.overlap i hi
    (families_stable (ℂ × Z) (X := fun _ => S) (V := fun _ => (onModel hg P).Total)
      (fun _ => (onModel hg P).A) c H e N)
    h.localFamilies T (forget hg c P ∘ q) hq x he

/-- Local lifting on the source branch, retaining the original base map. -/
theorem relative_plot_lift (hφ : ComplexBase.Hol M N φ)
    (hs : RelativeCharts hg c φ a P M) (h : CenterCharts hg c P O N)
    (T : Parameter) (q : T.Pts → src hg c φ a P)
    (hq : relative hg c φ a P M T q) (x : T.Pts) :
    ∃ W : Set T.Pts, ∃ hW : IsOpen W, x ∈ W ∧
      sourceFamilies hg c φ a M P (paramPart T W hW)
        (fun t => includeSource hg c φ a P (q (pin T W hW t))) := by
  obtain ⟨hb,hm⟩ := (centered_bihol hg c φ a P O hφ hs h T q).mp hq
  obtain ⟨W,hW,hx,hw⟩ := marked_plot_lift hg c P O h T _ hm x
  refine ⟨W,hW,hx,(family_iff hg c φ a hφ P _ _).mpr ?_⟩
  exact ⟨M.stable _ _ _ _ hb (pin_hol T W hW),hw⟩

end BundleTypes.Representatives
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
