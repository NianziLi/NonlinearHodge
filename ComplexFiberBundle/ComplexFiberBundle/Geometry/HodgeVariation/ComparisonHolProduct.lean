import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonProductVelocity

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


variable {s₀ r : S}

/-- An arbitrary holomorphic product of the de Rham fibration, in the
two plot tests of `NormalizedDeRhamChart`. No normalization of its fiber coordinate or
choice of surface marking is required. -/
structure HolProduct (L : ComplexLieChart e) (A : SmoothProjectiveCurves f) (s₀ : S) where
  U : Set S
  isOpen : IsOpen U
  mem : s₀ ∈ U
  τ : Part L A U ≃ (↥U × FiberSpace L (curveCoordinates A) s₀)
  base_eq : ∀ z : Part L A U, (τ z).1.val = z.val.val.1
  forward : ∀ (P : Parameter) (q : P.Pts → Part L A U),
    ChartPlot (Classifying L (curveCoordinates A)) P (fun t => (q t).val.val) →
      ChartPlot (Classifying L (curveCoordinates A)) P (fun t => (τ (q t)).2.val.val)
  inverse : ∀ (P : Parameter) (b : P.Pts → ↥U)
    (q : P.Pts → FiberSpace L (curveCoordinates A) s₀),
    BasePlot A P (fun t => (b t).val) →
    ChartPlot (Classifying L (curveCoordinates A)) P (fun t => (q t).val.val) →
    ChartPlot (Classifying L (curveCoordinates A)) P (fun t => (τ.symm (b t,q t)).val.val)

def Marking.product (T : Marking L A s₀) : HolProduct L A s₀ :=
  ⟨T.U,T.openU,T.center,T.τ,T.base_eq,fun P q h => (T.forward P q h).2,T.inverse⟩

theorem read_open {U : Set S} (ho : IsOpen U)
    (H : Part L A U → SmoothPart L (curveCoordinates A))
    (hh : ∀ (P : Parameter) (q : P.Pts → Part L A U),
      ChartPlot (Classifying L (curveCoordinates A)) P (fun t => (q t).val.val) →
        ChartPlot (Classifying L (curveCoordinates A)) P (fun t => (H (q t)).val))
    (B D : QuotientChart L (curveCoordinates A)) (x : B.D.Pts) (y : D.D.Pts)
    (hx : (B.c x).1 ∈ U) (hy : H ⟨chartPoint B x,hx⟩ = chartPoint D y) :
    ∃ F : Coord B.D.dim → Coord D.D.dim, F x.val = y.val ∧
      ContDiffAt ℝ ω F x.val ∧
      ∀ᶠ z in 𝓝 x.val, ∃ (a : B.D.Pts) (b : D.D.Pts) (ha : (B.c a).1 ∈ U),
        a.val = z ∧ b.val = F z ∧ H ⟨chartPoint B a,ha⟩ = chartPoint D b := by
  have hB : ChartPlot (Classifying L (curveCoordinates A)) B.D B.c :=
    ChartPlot.of_saturated (classifying_stable L _) B.saturated
      (fun t => B.regular (classifying_stable L _) ⟨t,rfl⟩)
  let W := {z : B.D.Pts | (B.c z).1 ∈ U}
  have hW : IsOpen W := ho.preimage (projection_base (q := chartPoint B) hB).1
  let P := paramPart B.D W hW
  let i := pin B.D W hW
  have hP : IsOpen P.region := B.openD.isOpenEmbedding_subtypeVal.isOpenMap _ hW
  have hi : Topology.IsOpenEmbedding i :=
    Topology.IsOpenEmbedding.of_comp _ B.openD.isOpenEmbedding_subtypeVal
      hP.isOpenEmbedding_subtypeVal
  have hv (u : P.Pts) : i u ∈ W := by
    obtain ⟨w,hw,he⟩ := u.property
    rw [show i u = w from Subtype.ext he.symm]
    exact hw
  let q : P.Pts → Part L A U := fun t => ⟨chartPoint B (i t),hv t⟩
  let t : P.Pts := ⟨x.val,x,hx,rfl⟩
  have hi' : ParamHol P B.D i := ⟨hi.continuous,fun _ => ⟨id,
    Eventually.of_forall (fun _ => differentiableAt_id),Eventually.of_forall (fun _ => rfl)⟩⟩
  obtain ⟨F,hF,dF,eF⟩ := chart_analytic hP D y (hh P q (hB.precomp hi')) t
    (congrArg Subtype.val hy.symm)
  refine ⟨F,hF,dF,?_⟩
  filter_upwards [eF] with z hz
  obtain ⟨a,b,ha,hb,he⟩ := hz
  exact ⟨i a,b,hv a,ha,hb,Subtype.ext he.symm⟩

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
