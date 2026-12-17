import ComplexFiberBundle.Geometry.KahlerFibrations.FixedMetricReduction

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open ComplexFiberBundle.Geometry.ChernConnections.Assoc423 (realManifold)
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieAlgebras
open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι} {Ω : Forms n Y}
  {G S X : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
  {f : X.carrier → S.carrier} {U : FrameAtlas (evalGroup (polarizedGroup L)) f}

local notation "Z" => Coord n

/-- All cscK forms in this Chern class are in the orbit of the initial
metric by automorphisms in the identity component of the polarized group. -/
def CscKTransitive (A : PolarizedAction L (complexFrame G)) (Ω : Forms n Y) : Prop :=
  letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  ∀ η : Forms n Y, Kahler η → InChernClass L η →
    (∃ r : ℝ, ∀ b : Patch n Y, ∀ x ∈ b.dom, CscK.scalar (η b) x = r) →
      ∃ g : (identityManifold G).carrier, pull (A.act (Subtype.val g)) Ω = η

omit [CompactSpace Y] [T2Space Y] in
/-- Each component of the full polarized group meets the stabilizer.
The connectedness hypothesis is imposed on neither the group nor the base. -/
theorem CscKTransitive.meets {A : PolarizedAction L (complexFrame G)}
    (ht : CscKTransitive A Ω) (ho : Kahler Ω) (hL : InChernClass L Ω)
    (hc : ∃ c : ℝ, ∀ b : Patch n Y, ∀ x ∈ b.dom, CscK.scalar (Ω b) x = c) :
    ∀ g : G.carrier, ∃ k : polarizedStabilizer A Ω, g ∈ connectedComponent (k : G.carrier) := by
  let : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  apply (meets_components_iff_orbit A Ω).mpr
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨g,rfl⟩
  have h := orbitCscKFamily A ho hL hc
  obtain ⟨u,hu⟩ := ht _ (h.kahler g (mem_univ _)) (h.polarized g (mem_univ _))
    (h.scalar_eq g (mem_univ _))
  exact ⟨u.val,u.property,hu⟩

namespace SmoothProducts
variable {κ : Type*} {H : TotalLineAtlas X κ} {D : SmoothProducts H L f}

/-- The quotient maps of the holomorphic and isometric frame bundles land
in the given total space. Both use the specified model, on every component. -/
def CoupledTo (A : PolarizedAction L (complexFrame G)) (m : D.Metric)
    (Ω : Forms n Y) (c : ℝ) : Prop :=
  letI : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  ∃ (P : PolarizedProducts H L f) (g : S.carrier → S.carrier → G.carrier)
      (m' : RelativeMetric S.model L P.atlas),
    (∀ i, P.U i ⊆ D.U i ∧ g i i = 1 ∧
      ∀ s ∈ P.U i, ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ (g i) s ∧
        ∀ y, P.j i s y = D.j i s ((A.act (g i s)).e y)) ∧
    (∀ i s, m'.form i s = pull (A.act (g i s)) (m.form i s)) ∧
    IsCoupled (S := S) (X := X) A m' Ω c

theorem coupledTo_of_transitive {A : PolarizedAction L (complexFrame G)}
    (ht : CscKTransitive A Ω) (ho : Kahler Ω) (hL : InChernClass L Ω)
    {c : ℝ} (hc : ∀ b : Patch n Y, ∀ x ∈ b.dom, CscK.scalar (Ω b) x = c)
    (m : D.Metric) : CoupledTo A m Ω c := by
  let : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  let : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := realManifold S
  let : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ _
  obtain ⟨P,g,hg⟩ := D.holomorphicProducts A
  obtain ⟨m',hm,_⟩ := correctedMetric A m P g hg
  refine ⟨P,g,m',hg,hm,?_⟩
  have hu (i : S.carrier) : Matches L Ω (m'.form i i) := by
    have h := m'.family i
    have hi := P.atlas.hcover i
    obtain ⟨a,ha⟩ := ht _ (h.kahler _ hi) (h.polarized _ hi) (h.scalar_eq _ hi)
    exact Matches.symm ⟨_,A.lift a.val,ha⟩
  obtain ⟨T⟩ := m'.corrections Ω (fun i => ⟨i,mem_connectedComponent,hu i⟩)
  exact (T.associated (X := X) (S := S) A ho hL ⟨c,hc⟩ P.regular).coupled ho hL hc

end SmoothProducts

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
