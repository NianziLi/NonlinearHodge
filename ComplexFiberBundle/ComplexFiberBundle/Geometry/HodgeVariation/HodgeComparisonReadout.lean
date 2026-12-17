import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonTransitions

/-! Local-to-global comparison of the actual relative quotient spaces.
Only the fixed-monodromy coordinate of the forward comparison is tested
for real analyticity. Existence and regularity of a fiber correspondence
for an arbitrary semisimple group remain separate problems. -/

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

/-- A single centered pair of charts per point suffices. The marking
is a normalized holomorphic trivialization of the de Rham family. -/
def ReadoutAt (z : D) : Prop :=
  ∃ (C : GeometricChart plots) (B : QuotientChart L (curveCoordinates A))
    (x : C.D.Pts) (y : B.D.Pts) (T : Marking L A (p z)),
    C.c x = z ∧ H z = chartPoint B y ∧ LocalSection p C x A (p z) ∧
    AnalyticReadout T H C B x y

variable [T2Space G] [ConnectedSpace G]
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (hsemi : SemisimpleGroup G)
    (ho : ∀ z, (H z).val.1 = p z)
    (hp : ∀ C : GeometricChart plots, BasePlot A C.D (fun t => p (C.c t)))
    (hr : WithinFiber H plots) (h : ∀ z, ReadoutAt H plots p z)

include genus hsemi ho hp hr h in
theorem two_germs (z : D) :
    ∃ (C : GeometricChart plots) (B : QuotientChart L (curveCoordinates A))
      (x : C.D.Pts) (y : B.D.Pts),
      C.c x = z ∧ H z = chartPoint B y ∧
      (∃ F : Coord C.D.dim → Coord B.D.dim, F x.val = y.val ∧
        ContDiffAt ℝ ω F x.val ∧ Presents H C B x F) ∧
      ∃ g : Coord B.D.dim → Coord C.D.dim, g y.val = x.val ∧
        ContDiffAt ℝ ω g y.val ∧ PresentsInverse H C B y g := by
  obtain ⟨C,B,x,y,T,hx,hy,hs,hg⟩ := h z
  have hxy : H (C.c x) = chartPoint B y := by rw [hx,hy]
  have hπ : (B.c y).1 = p z := by rw [← ho,hy];rfl
  obtain ⟨F,hc,hf,he⟩ := readout_forward T H C B x y p ho (hp C) (by rw [hx]) hπ hg
  obtain ⟨r,hd,hi⟩ := fixed_of_within H hr C B x y hxy
  rw [hπ] at hi
  have ht := local_comparison H C B x y genus hsemi p ho hπ hc hs hf hd he hi
  exact ⟨C,B,x,y,hx,hy,⟨F,hc,hf,he⟩,ht.2.2⟩

include genus hsemi ho hp hr h in
theorem readout_comparison (hs : ParamStable plots) :
    let := familyTopology plots
    ∃ g : D ≃ₜ SmoothPart L (curveCoordinates A),
      g.toEquiv = H ∧ Forward g.toEquiv plots ∧ Backward g.toEquiv plots := by
  let := familyTopology plots
  have germs := two_germs H plots p genus hsemi ho hp hr h
  have cont (z : D) : ContinuousAt H z ∧ ContinuousAt H.symm (H z) := by
    obtain ⟨C,B,x,y,hx,hy,⟨F,hc,hf,he⟩,g,hg,dg,hi⟩ := germs z
    have e : H (C.c x) = chartPoint B y := by rw [hx,hy]
    have hC : Topology.IsOpenEmbedding C.c := chart_embedding C
    rw [hy,← hx]
    exact ⟨chart_cont B.openD hC (chartPoint_open B).continuous e hc hf.continuousAt he,
      chart_cont C.openD (chartPoint_open B) hC.continuous
        (show H.symm (chartPoint B y) = C.c x by rw [← e,H.symm_apply_apply])
        hg dg.continuousAt hi⟩
  have inv : Continuous H.symm := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨z,rfl⟩ := H.surjective y
    exact (cont z).2
  refine ⟨⟨H,continuous_iff_continuousAt.mpr (fun z => (cont z).1),inv⟩,rfl,?_,?_⟩
  · intro C B x y he
    obtain ⟨C',B',u,v,hu,hv,⟨F,hc,hf,he'⟩,_⟩ := germs (C.c x)
    have h' : B'.c v = B.c y := congrArg Subtype.val (hv.symm.trans he)
    exact forward_change H hs hu.symm h' hc hf he'
  · intro C B x y he
    obtain ⟨C',B',u,v,hu,hv,_,g,hc,hg,hi⟩ := germs (C.c x)
    have h' : B.c y = B'.c v := congrArg Subtype.val (he.symm.trans hv)
    exact backward_change H hs hu h' hc hg hi

end Comparison
namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}

open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {E Z ι η Δ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {V : Δ → S → Type*} [∀ a s, TopologicalSpace (V a s)]
    (J : ∀ a s, Atlas (V a s) E (CurveFiber f s) G ι)
    (K : Charts G Z η) (k : η)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)



theorem rel_stable (A : SmoothProjectiveCurves f) : ParamStable (relPlots J K k genus A) := by
  apply sumPlots.stable
  intro a P Q b i hb hi
  exact Descent.stable (families (ℂ × Z) (J a) (curves A genus) K k (Common.base A)) P Q
    (fun t => inclusion (ℂ × Z) (J a) (curves A genus) K k (b t)) i hb hi

/-- Real analytic comparison over the original curve family from
one marked fiber readout per point and fixed-fiber differentiability
of the inverses. Both directions use the quotient topologies. -/
theorem comparison_of_readout [T2Space G] [ConnectedSpace G] (hsemi : SemisimpleGroup G)
    (h : ∀ s, Marked.AtBase J (curves A genus) K k s ≃ FiberSpace L (curveCoordinates A) s)
    (hr : WithinFiber (total J K k genus h) (relPlots J K k genus A))
    (hχ : ∀ z, ReadoutAt (total J K k genus h) (relPlots J K k genus A)
      (basePoint (A := A) J K k genus) z) :
    let := familyTopology (relPlots J K k genus A)
    ∃ g : Marked.Total J (curves A genus) K k ≃ₜ DifferentialModuli.SmoothPart L (curveCoordinates A),
      g.toEquiv = total J K k genus h ∧
      Forward g.toEquiv (relPlots J K k genus A) ∧ Backward g.toEquiv (relPlots J K k genus A) :=
  readout_comparison _ _ _ genus hsemi (total_over J K k genus h)
    (dol_projection J K k genus) hr hχ (rel_stable J K k genus A)


end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
