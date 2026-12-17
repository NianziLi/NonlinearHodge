import ComplexFiberBundle.Geometry.HodgeVariation.MarkedParameterTransition
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedManifoldBase
import ComplexFiberBundle.Geometry.HodgeVariation.MovingRegularMark

noncomputable section
open Filter Topology Set TopologicalSpace
open scoped ContDiff Manifold
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover.Embeddings
open SurfaceMarking SurfaceMarking.MarkedAtlas SurfaceMarking.RadialMark
open DeRhamCharts OrbitDefect OrbitDefect.ProductChart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {X S : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace S] {ι κ : Type}
  {D : CurveDisks X ι} {M : Cover D (Coord n) κ}
  (T : M.Embeddings) (m : S ≃ₜ X)

/-- Use the actual projection of a disk patch and its given marking. -/
def familyCharts (b : T.base) :=
  markedCurveCharts (T.marking m b) (fun i => T.fiberChart i b)

theorem mark_source (b : T.base) (i : κ) (x : S) :
    x ∈ (T.familyCharts m b i).source ↔ m x ∈ M.U i :=
  ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩

theorem mark_target (b : T.base) (i : κ) (z : ℂ) :
    z ∈ (T.familyCharts m b i).target ↔ (b.val,z) ∈ (T.chart i).target :=
  ⟨fun h => h.1,fun h => ⟨h,mem_univ _⟩⟩

theorem inverse_member (b : T.base) (i j : κ) (z : ℂ) :
    (T.familyCharts m b i).symm z ∈ (T.familyCharts m b j).source ↔
    ((T.chart i).symm (b.val,z)).2 ∈ M.U j := by
  rw [T.mark_source]
  change m (m.symm _) ∈ _ ↔ _
  rw [m.apply_symm_apply]
  rfl

theorem chart_transition (b : T.base) (i j : κ) {z : ℂ}
    (hz : (b.val,z) ∈ (T.chart i).target) :
    T.familyCharts m b j ((T.familyCharts m b i).symm z) =
    ((T.chart j ∘ (T.chart i).symm) (b.val,z)).2 := by
  change (T.chart j (b.val,m (m.symm (((T.chart i).symm (b.val,z)).2)))).2 = _
  rw [m.apply_symm_apply,T.inv_pair i hz]
  rfl

theorem relative (m : S ≃ₜ X) :
    RelativeCoordinates (X := fun _ => S) (manifoldBase T.base n) (T.familyCharts m) := by
  let k : T.base × ℂ → Coord n × ℂ := fun w => (w.1.val,w.2)
  have ck : Continuous k := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  refine ⟨?_,?_,?_,?_⟩
  · intro b x
    obtain ⟨i,hi⟩ := M.all (m x)
    exact ⟨i,(T.mark_source m b i x).mpr hi⟩
  · intro i
    simp only [T.mark_target]
    exact (T.chart i).open_target.preimage ck
  · intro i j
    simp only [T.mark_target,T.inverse_member]
    exact ((T.chart i).symm.isOpen_inter_preimage
      ((M.op j).preimage continuous_snd)).preimage ck
  · intro b i j z hu hz hx
    change Coord n × ℂ at z
    let u := chartAt (Coord n) b
    change z.1 ∈ u.target at hu
    have hv : (u.symm z.1).val = z.1 := u.right_inv hu
    have h₁ := (T.mark_target m (u.symm z.1) i z.2).mp hz
    have h₂ := (T.inverse_member m (u.symm z.1) i j z.2).mp hx
    rw [hv,Prod.mk.eta] at h₁ h₂
    have hi := (T.chart i).map_target h₁
    rw [T.source_eq] at hi
    have dh := T.analytic_transition i j hi.1 hi.2 h₂
    rw [Prod.mk.eta,(T.chart i).right_inv h₁] at dh
    apply dh.differentiableAt.snd.congr_of_eventuallyEq
    filter_upwards [(T.chart i).open_target.mem_nhds h₁,
      continuousAt_fst (u.open_target.mem_nhds hu)] with w hw hw'
    have he : (u.symm w.1).val = w.1 := u.right_inv hw'
    have hw'' : ((u.symm w.1).val,w.2) ∈ (T.chart i).target := by rw [he]; exact hw
    exact (T.chart_transition m (u.symm w.1) i j hw'').trans
      (congrArg (fun v => ((T.chart j ∘ (T.chart i).symm) v).2) (Prod.ext he rfl))

theorem analytic_parameter (b : T.base) (x : S) (i : κ) :
    AnalyticAt ℂ (fun q => (T.chart i (q,m x)).2) b.val := by
  let z := D.e (M.index i) (m x)
  have h : AnalyticAt ℂ (fun q => z + M.l i q * M.p i z) b.val :=
    analyticAt_const.add ((M.l i).analyticAt _ |>.mul analyticAt_const)
  exact h.congr (Eventually.of_forall fun q => by dsimp only; rw [T.formula])

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover.Embeddings
end
