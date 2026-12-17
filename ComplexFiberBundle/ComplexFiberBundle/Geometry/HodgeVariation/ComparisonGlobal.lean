import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonTopology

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


variable (H : D ≃ SmoothPart L (curveCoordinates A)) (plots : Plots D) (p : D → S)

/-- The smooth fibration structure on the Dolbeault locus, expressed
only at the level of sections through points. -/
def Sections (A : SmoothProjectiveCurves f) : Prop :=
  ∀ (C : GeometricChart plots) (x : C.D.Pts), LocalSection p C x A (p (C.c x))

/-- Forward real analyticity in the two original quotient structures. -/
def Forward : Prop :=
  ∀ (C : GeometricChart plots) (B : QuotientChart L (curveCoordinates A))
    (x : C.D.Pts) (y : B.D.Pts), H (C.c x) = chartPoint B y →
      ∃ F : Coord C.D.dim → Coord B.D.dim,
        F x.val = y.val ∧ ContDiffAt ℝ ω F x.val ∧ Presents H C B x F

/-- Differentiability of each fixed-fiber inverse. Its coordinate
representative only has to agree with that inverse on the fixed fiber. -/
def Fixed : Prop :=
  ∀ (C : GeometricChart plots) (B : QuotientChart L (curveCoordinates A))
    (x : C.D.Pts) (y : B.D.Pts), H (C.c x) = chartPoint B y →
      ∃ r : Coord B.D.dim → Coord C.D.dim,
        DifferentiableAt ℝ r y.val ∧ InverseOnFiber H C B (B.c y).1 y r

/-- The conclusion for the actual quotient coordinate systems. -/
def Backward : Prop :=
  ∀ (C : GeometricChart plots) (B : QuotientChart L (curveCoordinates A))
    (x : C.D.Pts) (y : B.D.Pts), H (C.c x) = chartPoint B y →
      ∃ g : Coord B.D.dim → Coord C.D.dim,
        g y.val = x.val ∧ ContDiffAt ℝ ω g y.val ∧ PresentsInverse H C B y g

variable [T2Space G] [ConnectedSpace G]
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (hsemi : SemisimpleGroup G)
    (ho : ∀ z, (H z).val.1 = p z)
    (hsec : Sections (A := A) plots p)
    (hf : Forward H plots) (hr : Fixed H plots)

include genus hsemi ho hsec hf hr in
theorem backward : Backward H plots := by
  intro C B x y h
  obtain ⟨F,hc,hF,he⟩ := hf C B x y h
  obtain ⟨r,hd,hi⟩ := hr C B x y h
  have hπ : (B.c y).1 = p (C.c x) := by rw [← ho,h]; rfl
  have hs := hsec C x
  rw [← hπ] at hs
  exact (local_comparison H C B x y genus hsemi p ho rfl hc hs hF hd he hi).2.2

include genus hsemi ho hsec hf hr in
theorem homeomorphism (hD : ∀ z, ∃ C : GeometricChart plots, z ∈ range C.c) :
    letI := familyTopology plots
    ∃ g : D ≃ₜ SmoothPart L (curveCoordinates A), g.toEquiv = H := by
  letI := familyTopology plots
  have hb := backward H plots p genus hsemi ho hsec hf hr
  have ht (z : D) : ContinuousAt H z ∧ ContinuousAt H.symm (H z) := by
    obtain ⟨C,x,rfl⟩ := hD z
    obtain ⟨B,y,hy⟩ := (H (C.c x)).property
    have h : H (C.c x) = chartPoint B y := Subtype.ext hy.symm
    obtain ⟨F,hc,hF,he⟩ := hf C B x y h
    obtain ⟨g,hg,hg',hi⟩ := hb C B x y h
    rw [h]
    have ho₁ : Topology.IsOpenEmbedding C.c := chart_embedding C
    exact ⟨chart_cont B.openD ho₁ (chartPoint_open B).continuous h hc hF.continuousAt he,
      chart_cont C.openD (chartPoint_open B) ho₁.continuous
        (show H.symm (chartPoint B y) = C.c x by rw [← h,H.symm_apply_apply]) hg hg'.continuousAt hi⟩
  refine ⟨⟨H,continuous_iff_continuousAt.mpr (fun z => (ht z).1),?_⟩,rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨z,rfl⟩ := H.surjective y
  exact (ht z).2

include genus hsemi ho in
theorem normalized [TopologicalSpace D] (g : D ≃ₜ SmoothPart L (curveCoordinates A))
    (hg : g.toEquiv = H) (s : S) :
    ∃ U : Set S, IsOpen U ∧ ∃ hs : s ∈ U,
      ∃ F : {z : D // p z ∈ U} ≃ₜ (↥U × FiberSpace L (curveCoordinates A) s),
        (∀ z, (F z).1.val = p z.val) ∧
        ∀ (z : D) (hz : p z = s),
          F ⟨z,by rw [hz];exact hs⟩ = (⟨s,hs⟩,⟨H z,(ho z).trans hz⟩) := by
  obtain ⟨U,hU,hs,B,hp,hfix⟩ := normalizedDeRhamHomeomorph f A genus L hsemi s
  have hh : ∀ z, g z = H z := fun z => congrArg (fun e => Equiv.toFun e z) hg
  have hπ : ∀ z, (g z).val.1 = p z := fun z => by rw [hh,ho]
  let J : {z : D // p z ∈ U} ≃ₜ {z : SmoothPart L (curveCoordinates A) // z.val.1 ∈ U} :=
    g.subtype (fun z => by rw [hπ])
  refine ⟨U,hU,hs,J.trans B,fun z => (hp (J z)).trans (hπ _),?_⟩
  intro z hz
  let y : FiberSpace L (curveCoordinates A) s := ⟨H z,(ho z).trans hz⟩
  exact (congrArg B (Subtype.ext (hh z))).trans (hfix y)


end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
