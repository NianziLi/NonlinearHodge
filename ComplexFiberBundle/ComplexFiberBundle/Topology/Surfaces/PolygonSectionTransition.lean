import ComplexFiberBundle.Topology.Surfaces.OrientedEdgePresentation
import ComplexFiberBundle.Topology.Surfaces.PuncturedPolygonSection

/-! Compare the sections on the one-skeleton and the disk for an oriented
polygon presentation. This includes the constant boundary of a genus-zero disk. -/
noncomputable section
open Set Topology
open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonFace
open NzLean.HolomorphicConnections.PolygonEdgePresentation (Rose Letter)
open NzLean.HolomorphicConnections.FlatPrincipalDeckDescent
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan.Presentation
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {ι S G : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {s : S} {g : ℕ} (P : Presentation s g) (e : PolygonFace.Disk g ≃ₜ RoundDisk)

def diskMap : C(RoundDisk,S) := (⟨P.F,P.F.continuous⟩ : C(Space g .polygon,S)).comp (projects e)

def roseMap : C(Rose (Letter g),S) := (⟨P.F,P.F.continuous⟩ : C(Space g .polygon,S)).comp (polygonRose g)

theorem diskMap_quotient : IsQuotientMap (P.diskMap e) := by
  let : T2Space (Space g .polygon) := (polygonTopology g).2.1
  have hs : Function.Surjective (projects e) :=
    (chart_surjective g .polygon).comp e.symm.surjective
  exact P.F.isQuotientMap.comp
    ((projects e).continuous.isClosedMap.isQuotientMap (projects e).continuous hs)

theorem diskMap_fibre (he : RegularReading g e) (z w : RoundDisk)
    (hz : ‖z.val‖ < 1) (h : P.diskMap e z = P.diskMap e w) : z = w :=
  project_fibre e he.2.2 z w hz (P.F.injective h)

theorem roseMap_injective : Function.Injective P.roseMap :=
  P.F.injective.comp (polygonRose_injective g)

/-- The boundary of the characteristic disk factors continuously and uniquely
through the embedded rose, including at the vertex and the midpoints. -/
theorem boundaryFactor (he : RegularReading g e) :
    ∃! b : C(Circle,Rose (Letter g)), ∀ z, P.diskMap e (diskRim z) = P.roseMap (b z) := by
  have h (z : Circle) : projects e (diskRim z) ∈ range (polygonRose g) :=
    (boundary_range e he _).mpr ⟨diskRim z,z.property,rfl⟩
  choose b hb using h
  have hc : Continuous b := by
    apply (polygonRose_isClosedEmbedding g).isEmbedding.continuous_iff.mpr
    rw [show polygonRose g ∘ b = projects e ∘ diskRim from funext hb]
    exact (projects e).continuous.comp diskRim.continuous
  refine ⟨⟨b,hc⟩,fun z => congrArg P.F (hb z).symm,?_⟩
  intro c hc'
  exact ContinuousMap.ext fun z => P.roseMap_injective
    ((hc' z).symm.trans (congrArg P.F (hb z).symm))

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- On the whole boundary the radial correction identifies the disk section
with the graph section. The same correction yields a section on the punctured
surface whose values agree along all identified boundary points. -/
theorem polygonSectionTransition (he : RegularReading g e)
    (Z : FiberBundleCore ι S G) (principal : PrincipalChanges Z)
    (τ : C(Rose (Letter g),Z.TotalSpace)) (hτ : ∀ y, Z.proj (τ y) = P.roseMap y)
    (δ : C(RoundDisk,Z.TotalSpace)) (hδ : ∀ z, Z.proj (δ z) = P.diskMap e z) :
    ∃ f : C(Circle,G),
      (∀ (z : Circle) (y : Rose (Letter g)), P.diskMap e (diskRim z) = P.roseMap y →
        actRight Z (δ (diskRim z)) (f z) = τ y) ∧
      ∃ u : C({x : S // x ≠ P.diskMap e diskOrigin},Z.TotalSpace),
        (∀ x, Z.proj (u x) = x.val) ∧
        ∀ z : RoundDisk, ∀ hz : z.val ≠ 0,
          u ⟨P.diskMap e z,diskNoncenter (P.diskMap_fibre e he) z hz⟩ =
            actRight Z (δ z) (f (unitAngle z hz)) := by
  obtain ⟨b,hb,_⟩ := P.boundaryFactor e he
  have h (z : Circle) : Z.proj ((δ.comp diskRim) z) = Z.proj ((τ.comp b) z) :=
    (hδ _).trans ((hb z).trans (hτ _).symm)
  obtain ⟨f,hf,_⟩ := principalSectionComparison Z principal (δ.comp diskRim) (τ.comp b) h
  have eq (z : Circle) (y : Rose (Letter g)) (hy : P.diskMap e (diskRim z) = P.roseMap y) :
      actRight Z (δ (diskRim z)) (f z) = τ y :=
    (hf z).trans (congrArg τ (P.roseMap_injective ((hb z).symm.trans hy)))
  refine ⟨f,eq,puncturedPolygonSection Z principal (P.diskMap e) (P.diskMap_quotient e)
    (P.diskMap_fibre e he) δ hδ f ?_⟩
  intro z w hw
  exact (eq z (b w) (hw.trans (hb w))).trans (hf w).symm

end ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan.Presentation
end
