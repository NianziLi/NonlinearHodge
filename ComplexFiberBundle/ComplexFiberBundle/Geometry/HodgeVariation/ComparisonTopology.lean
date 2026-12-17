import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonGerm

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


/-- Coarse topology tested on the family plots, with their original
parameter domains. -/
def familyTopology (plots : Plots D) : TopologicalSpace D where
  IsOpen := PlotOpen plots
  isOpen_univ := fun _ _ _ => isOpen_univ
  isOpen_inter V W hv hw := fun P q hq => (hv P q hq).inter (hw P q hq)
  isOpen_sUnion V hV := by
    intro P q hq
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun W hW => hV W hW P q hq

theorem chart_embedding (C : GeometricChart plots) :
    letI := familyTopology plots
    Topology.IsOpenEmbedding C.c := by
  letI := familyTopology plots
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap _ C.inj
  · intro U hu
    exact (C.open_iff U).mpr hu
  · refine ⟨fun V hV => (C.open_iff (C.c ⁻¹' V)).mp ?_⟩
    rw [image_preimage_eq_inter_range]
    exact hV.inter (show IsOpen (range C.c) from C.open_range)

theorem chart_cont {P Q : Parameter} {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {m : U → V} {a : P.Pts → U} {b : Q.Pts → V}
    (hb : IsOpen Q.region) (ha : Topology.IsOpenEmbedding a) (hbc : Continuous b)
    {x : P.Pts} {y : Q.Pts} {F : Coord P.dim → Coord Q.dim}
    (he : m (a x) = b y) (hc : F x.val = y.val) (hf : ContinuousAt F x.val)
    (h : ∀ᶠ z in 𝓝 x.val, ∃ u : P.Pts, ∃ v : Q.Pts,
       u.val = z ∧ v.val = F z ∧ m (a u) = b v) :
    ContinuousAt m (a x) := by
  rw [ContinuousAt,he,← ha.map_nhds_eq]
  apply tendsto_def.mpr
  intro s hs
  have h₁ : ∀ᶠ t in 𝓝 y, b t ∈ s := hbc.continuousAt.eventually (eventually_mem_set.mpr hs)
  have h₂ : ∀ᶠ z in 𝓝 y.val, ∃ t : Q.Pts, t.val = z ∧ b t ∈ s := by
    have ht := hb.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds h₁
    exact (eventually_iff.mpr ht).mono fun z ⟨t,ht,he⟩ => ⟨t,he,ht⟩
  have ht : Tendsto F (𝓝 x.val) (𝓝 y.val) := hc ▸ hf.tendsto
  have hv : Tendsto (@Subtype.val _ (· ∈ P.region)) (𝓝 x) (𝓝 x.val) :=
    continuous_subtype_val.continuousAt
  change ∀ᶠ t in 𝓝 x, m (a t) ∈ s
  filter_upwards [hv.eventually h,hv.eventually (ht.eventually h₂)] with t ht h₂
  obtain ⟨u,v,hu,hv,h⟩ := ht
  obtain ⟨v',hv',hb'⟩ := h₂
  rw [← show u = t from Subtype.ext hu,h,show v = v' from Subtype.ext (hv.trans hv'.symm)]
  exact hb'

variable (H : D ≃ SmoothPart L (curveCoordinates A))
    (C : GeometricChart plots) (B : QuotientChart L (curveCoordinates A))
    (x : C.D.Pts) (y : B.D.Pts)
    {F : Coord C.D.dim → Coord B.D.dim} {r : Coord B.D.dim → Coord C.D.dim}
    {s : S}

def PresentsInverse (g : Coord B.D.dim → Coord C.D.dim) : Prop :=
  ∀ᶠ z in 𝓝 y.val, ∃ b : B.D.Pts, ∃ a : C.D.Pts,
    b.val = z ∧ a.val = g z ∧ H.symm (chartPoint B b) = C.c a

theorem inverse_presentation (hc : F x.val = y.val)
    (hf : ContDiffAt ℝ ω F x.val) (he : Presents H C B x F)
    (hb : Function.Bijective (fderiv ℝ F x.val)) :
    ∃ g : Coord B.D.dim → Coord C.D.dim, g y.val = x.val ∧
      ContDiffAt ℝ ω g y.val ∧ PresentsInverse H C B y g := by
  obtain ⟨g,hg,hL,hR⟩ := real_inverse hf hb
  have hg₀ := hL.self_of_nhds
  rw [hc] at hg₀ hg hR
  have ht : Tendsto g (𝓝 y.val) (𝓝 x.val) := hg₀ ▸ hg.continuousAt.tendsto
  refine ⟨g,hg₀,hg,?_⟩
  filter_upwards [ht.eventually he,hR] with z hz hz'
  obtain ⟨a,b,ha,hb',h⟩ := hz
  exact ⟨b,a,hb'.trans hz',ha,by rw [← h,H.symm_apply_apply]⟩

theorem chart_homeomorphism (h : H (C.c x) = chartPoint B y)
    (hc : F x.val = y.val) (hf : ContDiffAt ℝ ω F x.val) (he : Presents H C B x F)
    (hb : Function.Bijective (fderiv ℝ F x.val)) :
    letI := familyTopology plots
    ContinuousAt H (C.c x) ∧ ContinuousAt H.symm (chartPoint B y) := by
  letI := familyTopology plots
  have ho : Topology.IsOpenEmbedding C.c := chart_embedding C
  obtain ⟨g,hg,hg',hi⟩ := inverse_presentation H C B x y hc hf he hb
  exact ⟨chart_cont B.openD ho (chartPoint_open B).continuous h hc hf.continuousAt he,
    chart_cont C.openD (chartPoint_open B) ho.continuous
      (show H.symm (chartPoint B y) = C.c x by rw [← h,H.symm_apply_apply]) hg hg'.continuousAt hi⟩

variable [T2Space G] [ConnectedSpace G]

/-- The dimension comparison, Jacobian isomorphism and inverse germ
are derived simultaneously. No dimension or homeomorphism assumption
enters this calculation. -/
theorem local_comparison (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (hsemi : SemisimpleGroup G) (p : D → S) (ho : ∀ z, (H z).val.1 = p z)
    (hy : (B.c y).1 = s) (hc : F x.val = y.val)
    (hsec : LocalSection p C x A s) (hf : ContDiffAt ℝ ω F x.val)
    (hr : DifferentiableAt ℝ r y.val)
    (he : Presents H C B x F) (hi : InverseOnFiber H C B s y r) :
    Function.Bijective (fderiv ℝ F x.val) ∧
    (∃ T : Submodule ℝ (Coord B.D.dim), (∀ w, w ∈ T ↔ FiberVelocity B s y w) ∧
      Module.finrank ℝ (Coord C.D.dim) =
        Module.finrank ℝ (Coord (A.baseDimension s)) + Module.finrank ℝ T ∧
      Module.finrank ℝ (Coord (A.baseDimension s)) + Module.finrank ℝ T =
        Module.finrank ℝ (Coord B.D.dim)) ∧
    ∃ g : Coord B.D.dim → Coord C.D.dim, g y.val = x.val ∧
      ContDiffAt ℝ ω g y.val ∧ PresentsInverse H C B y g := by
  have hb := differential H C B x y genus hsemi p ho hy hc hsec hf hr he hi
  obtain ⟨T,hT,_,hd⟩ := deRhamTangentDimension genus hsemi B y hy
  have e := LinearEquiv.ofBijective (fderiv ℝ F x.val).toLinearMap hb
  exact ⟨hb,⟨T,hT,e.finrank_eq.trans hd,hd.symm⟩,inverse_presentation H C B x y hc hf he hb⟩


end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
