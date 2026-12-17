import ComplexFiberBundle.Topology.Surfaces.ComplexLocalGenerator

noncomputable section
open Set Metric Filter
open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonFace
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


variable {S : Type*} [TopologicalSpace S] {g : ℕ} (F : Space g .polygon ≃ₜ S)

variable [ChartedSpace ℂ S]

/-- This criterion is evaluated on the target surface: it does not
mention the class on the polygon, or its image. -/
def ComplexFundamentalClass (A : PositiveDisk g) (v : CellularH2 F .absolute) : Prop :=
  (∀ w : CellularH2 F .absolute, Fundamental F A w ↔ w = v) ∧
  Generates F v ∧
  ∀ p : Inside g, TargetPuncture F p ∧ Function.Bijective (localize F p) ∧
    Generates F (localize F p v) ∧
    ∀ t : CellularH2 F (.punctured p), ComplexLocal F A p t ↔ t = localize F p v

theorem complex_fundamental_unique (A : PositiveDisk g)
    {v w : CellularH2 F .absolute} (hv : ComplexFundamentalClass F A v)
    (hw : ComplexFundamentalClass F A w) : v = w :=
  (hw.1 v).mp ((hv.1 v).mpr rfl)

theorem push_positive (A : PositiveDisk g) (ha : PositiveOnFace F A)
    (u : H2 g .polygon .absolute)
    (hu : relative g .polygon u = qRelative g (diskClass g)) :
    ComplexFundamentalClass F A (pushH2 F .absolute u) := by
  have hlocal (p : Inside g) : localize F p (pushH2 F .absolute u) =
      pushH2 F (.punctured p) (qLocal p (diskOrientation p)) := by
    rw [localize_natural]
    exact congrArg (pushH2 F _) ((congrArg (restrictAt .polygon p) hu).trans
      (localization_natural p (diskClass g)))
  have hfund : Fundamental F A (pushH2 F .absolute u) := by
    intro p
    rw [hlocal]
    exact positive_local F A ha p
  obtain ⟨z,hz,hgen,_⟩ := cellularOrientation g
  have he := relative_injective g .polygon (hu.trans hz.symm)
  refine ⟨fun w => ⟨fun h => fundamental_unique F A h hfund,fun h => h.symm ▸ hfund⟩,
    push_generator F (he.symm ▸ hgen),?_⟩
  intro p
  refine ⟨targetPuncture F p,localize_bijective F p,?_,
    fun t => ⟨fun ht => local_unique F A p ht (hfund p),
      fun ht => ht.symm ▸ hfund p⟩⟩
  rw [hlocal]
  exact push_generator F (positive_local_generators p).2

/-- Transport of the positive cellular class to the unique complex
fundamental class detected on the actual face of S. -/
theorem comparison (A : PositiveDisk g) (ha : PositiveOnFace F A) :
    ∃ (u : H2 g .polygon .absolute) (v : CellularH2 F .absolute),
      relative g .polygon u = qRelative g (diskClass g) ∧
      IntegralGenerator u ∧ ComplexFundamentalClass F A v ∧
      pushH2 F .absolute u = v := by
  obtain ⟨u,hu,hgen,_⟩ := cellularOrientation g
  exact ⟨u,_,hu,hgen,push_positive F A ha u hu,rfl⟩

/-- The index is left existential here. The number of complex periods
needed to identify the index is not assumed. -/
theorem markedComplexClass [IsManifold 𝓘(ℂ,ℂ) ⊤ S]
    [T2Space S] [ConnectedSpace S] [CompactSpace S] :
    ∃ k : ℕ, ∀ s : S, ∃ (G : Space k .polygon ≃ₜ S) (A : PositiveDisk k)
      (u : H2 k .polygon .absolute) (v : CellularH2 G .absolute),
      G (.rim (vertex k)) = s ∧ PositiveOnFace G A ∧
      relative k .polygon u = qRelative k (diskClass k) ∧
      IntegralGenerator u ∧ ComplexFundamentalClass G A v ∧
      pushH2 G .absolute u = v := by
  obtain ⟨k,hk⟩ := orientedMarkedPolygon (S:=S)
  refine ⟨k,fun s => ?_⟩
  obtain ⟨G,A,hg,ha⟩ := hk s
  obtain ⟨u,v,hu,hgen,hv,he⟩ := comparison G A ha
  exact ⟨G,A,u,v,hg,ha,hu,hgen,hv,he⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
end
