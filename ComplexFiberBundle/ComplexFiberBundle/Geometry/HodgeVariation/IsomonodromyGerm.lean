import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonAllProducts
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonMarkedGerm

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}

/-- In a product, replace the character by that of the central point
and retain the actual base point. -/
def horizontalSection (T : HolProduct L A s) (x z : Part L A T.U) :=
  (T.τ.symm ((T.τ z).1,(T.τ x).2)).val

theorem horizontalSection_hol (T : HolProduct L A s) (x : Part L A T.U)
    (P : Parameter) (q : P.Pts → Part L A T.U)
    (hq : ChartPlot (Classifying L (curveCoordinates A)) P (fun t => (q t).val.val)) :
    ChartPlot (Classifying L (curveCoordinates A)) P
      (fun t => (horizontalSection T x (q t)).val) := by
  refine T.inverse P (fun t => (T.τ (q t)).1) (fun _ => (T.τ x).2) ?_ ?_
  · simp only [T.base_eq]
    exact projection_base (q := fun t => (q t).val) hq
  · obtain ⟨B,b,hb⟩ := (T.τ x).2.val.property
    have hB : ChartPlot (Classifying L (curveCoordinates A)) B.D B.c :=
      ChartPlot.of_saturated (classifying_stable L _) B.saturated
        (fun t => B.regular (classifying_stable L _) ⟨t,rfl⟩)
    have hc : ParamHol P B.D (fun _ => b) := ⟨continuous_const,fun _ =>
      ⟨fun _ => b.val,Eventually.of_forall (fun _ => differentiableAt_const _),
        Eventually.of_forall (fun _ => rfl)⟩⟩
    simpa only [hb] using hB.precomp hc

/-- Pull the isomonodromy leaf back in an arbitrary source quotient
chart by a comparison whose inverse is smooth in those charts. -/
theorem horizontalSection_germ (H : D ≃ Part L A U) (hs : SmoothInCharts H plots)
    (T : HolProduct L A s) (C : GeometricChart plots) (a : C.D.Pts)
    (h : (H (C.c a)).val.val.1 ∈ T.U) :
    ∃ R : Coord C.D.dim → Coord C.D.dim,
      R a.val = a.val ∧ ContDiffAt ℝ ∞ R a.val ∧
      ∀ᶠ z in 𝓝 a.val, ∃ (u v : C.D.Pts)
        (hu : (H (C.c u)).val.val.1 ∈ T.U)
        (hv : (H (C.c v)).val.val.1 ∈ T.U),
        u.val = z ∧ v.val = R z ∧
        T.τ ⟨(H (C.c v)).val,hv⟩ =
          ((T.τ ⟨(H (C.c u)).val,hu⟩).1,(T.τ ⟨(H (C.c a)).val,h⟩).2) := by
  obtain ⟨B,b,hb⟩ := (H (C.c a)).val.property
  have he : chartPoint B b = (H (C.c a)).val := Subtype.ext hb
  have ht : (B.c b).1 ∈ T.U := by rw [hb]; exact h
  let x : Part L A T.U := ⟨chartPoint B b,ht⟩
  have hx : horizontalSection T x x = chartPoint B b := by
    simp only [horizontalSection,Prod.mk.eta,Equiv.symm_apply_apply]; rfl
  obtain ⟨K,hK,dK,eK⟩ := read_open T.isOpen (horizontalSection T x)
    (horizontalSection_hol T x) B B b b ht hx
  obtain ⟨F,G,hF,hG,dF,dG,_,eF,eG⟩ := hs C a B b he
  have dk : ContDiffAt ℝ ∞ K (F a.val) := by rw [hF]; exact dK.of_le (by simp)
  have dg : ContDiffAt ℝ ∞ G ((K ∘ F) a.val) := by rw [Function.comp_apply,hF,hK]; exact dG
  have tF : Tendsto F (𝓝 a.val) (𝓝 b.val) := hF ▸ dF.continuousAt.tendsto
  have tK : Tendsto K (𝓝 b.val) (𝓝 b.val) := by
    simpa only [hK] using dK.continuousAt.tendsto
  refine ⟨G ∘ K ∘ F,by simp only [Function.comp_apply,hF,hK,hG],
    dg.comp _ (dk.comp _ dF),?_⟩
  filter_upwards [eF,tF.eventually eK,tF.eventually (tK.eventually eG)] with z hz hk hg
  obtain ⟨u,i,eu,ei,hi⟩ := hz
  obtain ⟨i',j,hu,ei',ej,hj⟩ := hk
  obtain ⟨j',v,ej',ev,hv⟩ := hg
  have hii : i' = i := Subtype.ext (ei'.trans ei.symm)
  have hjj : j' = j := Subtype.ext (ej'.trans ej.symm)
  subst i' j'
  have hx' : x = ⟨(H (C.c a)).val,h⟩ := Subtype.ext he
  have hu' : (H (C.c u)).val.val.1 ∈ T.U := by rw [hi];exact hu
  have hi' : (⟨chartPoint B i,hu⟩ : Part L A T.U) =
      ⟨(H (C.c u)).val,hu'⟩ := Subtype.ext hi.symm
  let y := T.τ.symm ((T.τ ⟨chartPoint B i,hu⟩).1,(T.τ x).2)
  have hy : (H (C.c v)).val = y.val := hv.trans hj.symm
  have hv' : (H (C.c v)).val.val.1 ∈ T.U := by rw [hy];exact y.property
  refine ⟨u,v,hu',hv',eu,ev,?_⟩
  have eq : (⟨(H (C.c v)).val,hv'⟩ : Part L A T.U) = y := Subtype.ext hy
  rw [eq,← hi',← hx']
  exact T.τ.apply_symm_apply _

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
