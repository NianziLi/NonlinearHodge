import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonReadout

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison


variable {U V : Type*} {r : Plots U} {s : Plots V}

private theorem change_domain (hr : ParamStable r)
    {A C : GeometricChart r} {x : A.D.Pts} {u : C.D.Pts} (h : A.c x = C.c u) :
    A.transition C x.val = u.val ∧ ContDiffAt ℝ ω (A.transition C) x.val ∧
      ∀ᶠ z in 𝓝 x.val, ∃ a : A.D.Pts, ∃ c : C.D.Pts,
        a.val = z ∧ c.val = A.transition C z ∧ A.c a = C.c c := by
  have hx : x.val ∈ A.overlap C := ⟨x,⟨u,h.symm⟩,rfl⟩
  have hd : DifferentiableOn ℂ (A.transition C) (A.overlap C) :=
    fun z hz => (A.differentiableAt_transition C hr hz).differentiableWithinAt
  have hj := NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_analyticOnNhd
    (A.open_overlap C) hd
  refine ⟨A.transition_apply C x u h,(hj _ hx).contDiffAt.restrict_scalars ℝ,?_⟩
  filter_upwards [(A.open_overlap C).eventually_mem hx] with z hz
  obtain ⟨a,⟨c,he⟩,rfl⟩ := hz
  exact ⟨a,c,rfl,(A.transition_apply C a c he.symm).symm,he.symm⟩

/-- Analyticity expressed independently of any extension of a map
away from the smooth locus. The graph need only be specified there. -/
def Graph (R : U → V → Prop) (C : GeometricChart r) (B : GeometricChart s)
    (x : C.D.Pts) (y : B.D.Pts) : Prop :=
  ∃ F : Coord C.D.dim → Coord B.D.dim, F x.val = y.val ∧ ContDiffAt ℝ ω F x.val ∧
    ∀ᶠ z in 𝓝 x.val, ∃ a : C.D.Pts, ∃ b : B.D.Pts,
      a.val = z ∧ b.val = F z ∧ R (C.c a) (B.c b)

theorem Graph.change {R : U → V → Prop} (hr : ParamStable r) (hs : ParamStable s)
    {A C : GeometricChart r} {B D : GeometricChart s}
    {x : A.D.Pts} {y : D.D.Pts} {u : C.D.Pts} {v : B.D.Pts}
    (h : Graph R C B u v) (hx : A.c x = C.c u) (hy : B.c v = D.c y) :
    Graph R A D x y := by
  obtain ⟨F,hF,dF,h⟩ := h
  obtain ⟨h₁,d₁,hA⟩ := change_domain hr hx
  obtain ⟨h₂,d₂,hB⟩ := change_domain hs hy
  have ht : Tendsto (A.transition C) (𝓝 x.val) (𝓝 u.val) :=
    h₁ ▸ d₁.continuousAt.tendsto
  have ht' : Tendsto F (𝓝 u.val) (𝓝 v.val) := hF ▸ dF.continuousAt.tendsto
  refine ⟨B.transition D ∘ F ∘ A.transition C,by simp only [Function.comp_apply,h₁,hF,h₂],?_,?_⟩
  · have dt : ContDiffAt ℝ ω (F ∘ A.transition C) x.val :=
      ContDiffAt.comp _ (by rw [h₁];exact dF) d₁
    exact ContDiffAt.comp _ (by rw [Function.comp_apply,h₁,hF];exact d₂) dt
  filter_upwards [hA,ht.eventually h,ht.eventually (ht'.eventually hB)] with z ha hc hb
  obtain ⟨a,c,ha,hc₁,eq₁⟩ := ha
  obtain ⟨c',b,hc',hb₁,hR⟩ := hc
  obtain ⟨b',d,hb',hd,eq₂⟩ := hb
  have ec : c = c' := Subtype.ext (hc₁.trans hc'.symm)
  have eb : b' = b := Subtype.ext (hb'.trans hb₁.symm)
  exact ⟨a,d,ha,hd,by rw [eq₁,← eq₂,ec,eb];exact hR⟩

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


theorem forward_change (H : D ≃ SmoothPart L (curveCoordinates A)) (hr : ParamStable plots)
    {C C' : GeometricChart plots} {B B' : QuotientChart L (curveCoordinates A)}
    {x : C.D.Pts} {y : B.D.Pts} {u : C'.D.Pts} {v : B'.D.Pts}
    (hx : C.c x = C'.c u) (hy : B'.c v = B.c y)
    {F : Coord C'.D.dim → Coord B'.D.dim} (hc : F u.val = v.val)
    (hf : ContDiffAt ℝ ω F u.val) (he : Presents H C' B' u F) :
    ∃ f : Coord C.D.dim → Coord B.D.dim, f x.val = y.val ∧
      ContDiffAt ℝ ω f x.val ∧ Presents H C B x f := by
  let R := fun z q => (H z).val = q
  have h : Graph R C' B' u v := by
    refine ⟨F,hc,hf,?_⟩
    filter_upwards [he] with z hz
    obtain ⟨a,b,ha,hb,h⟩ := hz
    exact ⟨a,b,ha,hb,congrArg Subtype.val h⟩
  obtain ⟨f,hc',hd,he'⟩ := h.change hr (classifying_stable L _) hx hy
  refine ⟨f,hc',hd,?_⟩
  filter_upwards [he'] with z hz
  obtain ⟨a,b,ha,hb,h⟩ := hz
  exact ⟨a,b,ha,hb,Subtype.ext h⟩

theorem backward_change (H : D ≃ SmoothPart L (curveCoordinates A)) (hr : ParamStable plots)
    {C C' : GeometricChart plots} {B B' : QuotientChart L (curveCoordinates A)}
    {x : C.D.Pts} {y : B.D.Pts} {u : C'.D.Pts} {v : B'.D.Pts}
    (hx : C'.c u = C.c x) (hy : B.c y = B'.c v)
    {F : Coord B'.D.dim → Coord C'.D.dim} (hc : F v.val = u.val)
    (hf : ContDiffAt ℝ ω F v.val) (he : PresentsInverse H C' B' v F) :
    ∃ f : Coord B.D.dim → Coord C.D.dim, f y.val = x.val ∧
      ContDiffAt ℝ ω f y.val ∧ PresentsInverse H C B y f := by
  let R := fun q z => q = (H z).val
  have h : Graph R B' C' v u := by
    refine ⟨F,hc,hf,?_⟩
    filter_upwards [he] with z hz
    obtain ⟨a,b,ha,hb,h⟩ := hz
    have eq : chartPoint B' a = H (C'.c b) := by rw [← h,H.apply_symm_apply]
    exact ⟨a,b,ha,hb,congrArg Subtype.val eq⟩
  obtain ⟨f,hc',hd,he'⟩ := h.change (classifying_stable L _) hr hy hx
  refine ⟨f,hc',hd,?_⟩
  filter_upwards [he'] with z hz
  obtain ⟨a,b,ha,hb,h⟩ := hz
  have eq : chartPoint B a = H (C.c b) := Subtype.ext h
  exact ⟨a,b,ha,hb,by rw [eq,H.symm_apply_apply]⟩


end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
