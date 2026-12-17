import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonParameter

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


abbrev Part (L : ComplexLieChart e) (A : SmoothProjectiveCurves f) (U : Set S) :=
  {z : SmoothPart L (curveCoordinates A) // z.val.1 ∈ U}

/-- A normalized de Rham chart with the two holomorphy tests of `NormalizedDeRhamChart`. -/
structure Marking (L : ComplexLieChart e) (A : SmoothProjectiveCurves f) (s : S) where
  U : Set S
  openU : IsOpen U
  center : s ∈ U
  τ : Part L A U ≃ (↥U × FiberSpace L (curveCoordinates A) s)
  forward : ∀ (P : Parameter) (q : P.Pts → Part L A U),
    ChartPlot (Classifying L (curveCoordinates A)) P (fun t => (q t).val.val) →
      BasePlot A P (fun t => (τ (q t)).1.val) ∧
      ChartPlot (Classifying L (curveCoordinates A)) P (fun t => (τ (q t)).2.val.val)
  inverse : ∀ (P : Parameter) (b : P.Pts → ↥U)
    (q : P.Pts → FiberSpace L (curveCoordinates A) s),
    BasePlot A P (fun t => (b t).val) →
    ChartPlot (Classifying L (curveCoordinates A)) P (fun t => (q t).val.val) →
    ChartPlot (Classifying L (curveCoordinates A)) P (fun t => (τ.symm (b t,q t)).val.val)
  base_eq : ∀ z : Part L A U, (τ z).1.val = z.val.val.1
  normal : ∀ y : FiberSpace L (curveCoordinates A) s,
    τ ⟨y.val,by rw [y.property]; exact center⟩ = (⟨s,center⟩,y)

theorem marking [T2Space G] [ConnectedSpace G] (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (L : ComplexLieChart e) (hsemi : SemisimpleGroup G) (s : S) :
    Nonempty (Marking L A s) := by
  obtain ⟨U,hU,hs,T,⟨hf,hg⟩,hp,hn⟩ := normalizedDeRhamChart f A genus L hsemi s
  exact ⟨⟨U,hU,hs,T,hf,hg,hp,hn⟩⟩

variable {s : S} (T : Marking L A s)
    (H : D ≃ SmoothPart L (curveCoordinates A))
    (C : GeometricChart plots) (B : QuotientChart L (curveCoordinates A))
    (x : C.D.Pts) (y : B.D.Pts)

/-- This tests the second coordinate alone. Its values are read in
the ambient de Rham chart along the fixed fiber. -/
def AnalyticReadout : Prop :=
  ∃ G : Coord C.D.dim → Coord B.D.dim, G x.val = y.val ∧ ContDiffAt ℝ ω G x.val ∧
    ∀ᶠ z in 𝓝 x.val, ∃ a : C.D.Pts, ∃ b : B.D.Pts,
      ∃ h : (H (C.c a)).val.1 ∈ T.U, a.val = z ∧ b.val = G z ∧
        chartPoint B b = (T.τ ⟨H (C.c a),h⟩).2.val

/-- Vary the base and the de Rham argument independently. The new
point in the first fiber with the second point's marked character is
an actual holomorphic family of differential quotient classes. -/
theorem joint_family (p : D → S)
    (hp : BasePlot A C.D (fun t => p (C.c t)))
    (hx : p (C.c x) = s) (hy : (B.c y).1 = s) :
    ∃ (P : Parameter) (e : Coord P.dim ≃L[ℂ] Coord C.D.dim × Coord B.D.dim)
      (a : P.Pts → C.D.Pts) (b : P.Pts → B.D.Pts) (t : P.Pts)
      (r : P.Pts → SmoothPart L (curveCoordinates A)),
      IsOpen P.region ∧ e t.val = (x.val,y.val) ∧ r t = chartPoint B y ∧
      ChartPlot (Classifying L (curveCoordinates A)) P (fun u => (r u).val) ∧
      ∀ u, e u.val = ((a u).val,(b u).val) ∧
        ∃ (hu : p (C.c (a u)) ∈ T.U) (hv : (B.c (b u)).1 ∈ T.U),
          r u = (T.τ.symm (⟨p (C.c (a u)),hu⟩,(T.τ ⟨chartPoint B (b u),hv⟩).2)).val := by
  have hB : ChartPlot (Classifying L (curveCoordinates A)) B.D B.c :=
    ChartPlot.of_saturated (classifying_stable L _) B.saturated
      (fun t => B.regular (classifying_stable L _) ⟨t,rfl⟩)
  have hq := projection_base (q := chartPoint B) hB
  obtain ⟨P,e,a,b,t,hP,ha,hb,hta,htb,hw⟩ :=
    pair_domain C.openD B.openD (T.openU.preimage hp.1) (T.openU.preimage hq.1)
      x y (show p (C.c x) ∈ T.U by rw [hx];exact T.center)
      (show (B.c y).1 ∈ T.U by rw [hy];exact T.center)
  let α := fun z : P.Pts => (⟨p (C.c (a z)),(hw z).2.1⟩ : T.U)
  let β := fun z : P.Pts => (⟨chartPoint B (b z),(hw z).2.2⟩ : Part L A T.U)
  let r := fun z => (T.τ.symm (α z,(T.τ (β z)).2)).val
  have hβ := (T.forward P β (ChartPlot.precomp hB hb)).2
  have hr := T.inverse P α (fun z => (T.τ (β z)).2) (hp.precomp ha) hβ
  refine ⟨P,e,a,b,t,r,hP,by rw [(hw t).1,hta,htb],?_,hr,
    fun u => ⟨(hw u).1,(hw u).2.1,(hw u).2.2,rfl⟩⟩
  have ht : α t = (T.τ (β t)).1 := by
    apply Subtype.ext
    rw [T.base_eq]
    change p (C.c (a t)) = (B.c (b t)).1
    rw [hta,htb,hx,hy]
  dsimp only [r]
  rw [ht,Prod.mk.eta,T.τ.symm_apply_apply]
  exact congrArg (chartPoint B) htb


end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
