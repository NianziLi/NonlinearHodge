import ComplexFiberBundle.Geometry.HodgeVariation.DescendAfterPullback

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
open DeRhamCharts Marked

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w
variable {S G Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    (hg : ComplexSemisimple H e) (c : B → ι → OpenPartialHomeomorph S ℂ)
    (φ : U → B) (a : ∀ t, Y t ≃ₜ S)
    {M : ComplexBase U} {N : ComplexBase B}

local notation "F₀" => (ℂ × Z)



section AnalyticBase
variable {Z' : Type*} {r : Plots Z'} (p : Z' → U)

/-- The projection of a quotient plot is holomorphic if that of each
classifying family is holomorphic. -/
theorem descend_base (hp : ∀ T q, r T q → M.plots T (fun t => p (q t)))
    {T : Parameter} {q : T.Pts → Z'} (hq : Saturated r T q) :
    M.plots T (fun t => p (q t)) := by
  classical
  have hc : Continuous (fun t => p (q t)) := by
    apply continuous_def.mpr
    intro V ho
    exact saturated_preimage_open (V := p ⁻¹' V)
      (fun Q d hd => ho.preimage (hp Q d hd).1) hq
  refine ⟨hc,?_⟩
  intro x i hi
  let u : T.Pts → Z' → Option (Coord (M.dim i)) :=
    fun _ b => if p b ∈ (M.c i).source then some (M.c i (p b)) else none
  have hu : Invariant r T u := by
    intro Q k _ d hd y c hy
    have hm : p (d y) ∈ (M.c i).source := by
      by_contra h
      simp [u,h] at hy
    obtain ⟨g,hg,he⟩ := (hp Q d hd).2 y i hm
    refine ⟨g,hg,?_⟩
    have hv : ∀ᶠ z in 𝓝 y, p (d z) ∈ (M.c i).source :=
      (hp Q d hd).1.continuousAt ((M.c i).open_source.mem_nhds hm)
    filter_upwards [he,hv] with z hz ha
    simp only [u,ite_eq_left ha,hz]
  obtain ⟨g,hg,he⟩ := hq T id (ParamHol.ident T) (Coord (M.dim i)) u hu x _
    (show u x (q (id x)) = some (M.c i (p (q x))) by simp [u,hi])
  refine ⟨g,hg,?_⟩
  have hv : ∀ᶠ z in 𝓝 x, p (q z) ∈ (M.c i).source :=
    hc.continuousAt ((M.c i).open_source.mem_nhds hi)
  filter_upwards [he,hv] with z hz ha
  exact (Option.some.inj (by simpa only [u,id_eq,ite_eq_left ha] using hz)).symm
end AnalyticBase

/-- The pullback after taking the two ambient quotients. -/
def productPlots (M : ComplexBase U) (N : ComplexBase B) :
    Plots (Σ δ : Model.Index.{u,v,w} D hg, product hg c φ δ) :=
  sumPlots fun δ T q => M.plots T (fun z => (q z).val.2) ∧
    smoothPlots F₀ (X := fun _ => S) (V := fun _ => (Model.representative δ).Total)
      (fun _ => (Model.representative δ).A) c H e N T (fun z => (q z).val.1)

/-- The canonical comparison from the quotient of the pulled-back
families to the pullback of the quotients preserves all plots. -/
theorem pullback_comparison (M : ComplexBase U) (N : ComplexBase B)
    (T : Parameter) (q : T.Pts → Σ δ : Model.Index.{u,v,w} D hg, product hg c φ δ)
    (h : descendedPlots hg c φ M N T q) :
    productPlots hg c φ M N T q := by
  intro x
  obtain ⟨W,hW,hx,δ,d,hd,he⟩ := h x
  refine ⟨W,hW,hx,δ,d,⟨?_,?_⟩,he⟩
  · exact descend_base (r := pulledFamilies hg c φ M N δ)
      (fun z => z.val.2) (fun _ _ hh => hh.1) (q := fun z => includeProduct hg c φ δ (d z)) hd
  · have hr : Saturated (pulledFamilies hg c φ M N δ) (paramPart T W hW)
        (fun z => includeProduct hg c φ δ (d z)) := hd
    exact hr.mapWith (s := families F₀ (X := fun _ => S)
      (V := fun _ => (Model.representative δ).Total) (fun _ => (Model.representative δ).A)
      c H e N) (fun _ z => z.val.1) (fun _ _ _ _ ht => ht.2)

theorem product_forward (hφ : ComplexBase.Hol M N φ)
    (T : Parameter) (q : T.Pts → Σ δ : Model.Index.{u,v,w} D hg, src hg c φ a δ)
    (h : sourcePlots hg c φ a M T q) :
    productPlots hg c φ M N T (fun t => allEquiv hg c φ a (q t)) :=
  pullback_comparison hg c φ M N T _ ((descend_all_types hg c φ a hφ).1 T q h)

/-- The exact compatibility needed for holomorphy of the inverse on the
pullback of the family quotients is commutation of descent with base change. -/
theorem inverse_iff_descent (hφ : ComplexBase.Hol M N φ) :
    let e := allEquiv.{u,v,w} (D := D) hg c φ a
    (∀ T q, productPlots hg c φ M N T q →
      sourcePlots hg c φ a M T (fun z => e.symm (q z))) ↔
    productPlots.{u,v,w} (D := D) hg c φ M N = descendedPlots hg c φ M N := by
  intro e
  constructor
  · intro h
    funext T q
    apply propext
    refine ⟨fun hq => ?_,pullback_comparison hg c φ M N T q⟩
    have he := (descend_all_types hg c φ a hφ).1 T (fun z => e.symm (q z)) (h T q hq)
    change descendedPlots hg c φ M N T (fun t => e (e.symm (q t))) at he
    simpa only [Equiv.apply_symm_apply] using he
  · intro h T q hq
    rw [h] at hq
    exact (descend_all_types hg c φ a hφ).2 T q hq

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
