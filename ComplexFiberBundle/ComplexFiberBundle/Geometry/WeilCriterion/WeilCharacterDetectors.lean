import ComplexFiberBundle.Geometry.WeilCriterion.WeilProductCover
import ComplexFiberBundle.Geometry.WeilCriterion.WeilIntrinsicKernel
import ComplexFiberBundle.Geometry.WeilCriterion.WeilAdjointKernel
import ComplexFiberBundle.Geometry.WeilCriterion.AdjointCharacterForms
import ComplexFiberBundle.Geometry.Mabuchi.IdentitySemisimpleBracket
import ComplexFiberBundle.Geometry.Mabuchi.TorusCentralQuotient

noncomputable section
open Set Function Filter Topology TopologicalSpace ContinuousMonoidHom
open scoped Manifold ContDiff
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieAlgebras
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
namespace ComplexFiberBundle.Geometry.WeilCriterion.CentralProduct
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable (G : ComplexManifold.{0}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [ConnectedSpace G.carrier]
local notation "V" => G.model
local notation "H" => G.carrier
local notation "IG" => 𝓘(ℂ,G.model)
local notation "IC" => 𝓘(ℂ,ℂ)

/-- A single finite family of holomorphic characters detects both the
infinitesimal kernel of the adjoint representation and the free part
of the topological fundamental group. The universal cover is constructed
from the central presentation of the reductive group. -/
theorem detectors [LocallyPathConnectedSpace H] (red : IsReductiveComplexGroup G) :
    ∃ (r : ℕ) (χ : Fin r → (H →ₜ* ℂˣ)),
      (∀ i, MDifferentiable IG IC (fun x => (χ i x : ℂ))) ∧
      (∀ X : V, adjointDifferential G X = 0 →
        (∀ i, characterDifferential (χ i).toMonoidHom X = 0) → X = 0) ∧
      ∃ (L : Type) (_ : Group L) (_ : TopologicalSpace L) (_ : IsTopologicalGroup L)
        (_ : SimplyConnectedSpace L) (p : L →* H) (cover : IsCoveringMap p) (onto : Surjective p),
        ∀ c : FundamentalGroup H 1, IsOfFinOrder c ↔
          ∀ i, characterWindingHom p cover onto (χ i) (Additive.ofMul c) = 0 := by
  obtain ⟨r,S,grp,lie,conn,h,q,hf,hz,hc⟩ := red.1
  let : IsTopologicalGroup H := topologicalGroup_of_lieGroup IG ∞
  let : IsTopologicalGroup S.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,S.model) ∞
  have hss := identitySemisimpleBracket S h
  have hq := torusCentralQuotient G S r q hf hz hc
  have cov := quotientCover q hq
  have quotient := cov.isOpenMap.isQuotientMap cov.continuous hq.1
  let _ : Finite q.ker := hq.2.1
  refine ⟨r,continuousTorusQuotientCharacter q quotient,characterHol q hq,?_,?_⟩
  · intro X hx hχ
    have hmG : HolMul V H := (contMDiff_mul IG ⊤).mdifferentiable (by simp)
    have hmS : HolMul S.model S.carrier :=
      (contMDiff_mul 𝓘(ℂ,S.model) ⊤).mdifferentiable (by simp)
    exact torusQuotientCharacter_differential_separates_range q hq.1 _
      (centralHol q hq 0).hasMFDerivAt (fun i => characterHol q hq i 1)
      X (adjointKernel G hmG hmS hss q hq X hx) hχ
  · obtain ⟨U,top,gr,tg,sim,u,hu⟩ := chartedUniversalGroupCover S.model S.carrier
    obtain ⟨cover,onto⟩ := productCover q u cov hq.1 hu (groupCoverSurjective u hu)
    let _ : SimplyConnectedSpace (LogSpace r × U) := productSimply r
    let _ : Finite ((productMap q u).comp (MonoidHom.inr (LogSpace r) U)).ker :=
      finiteSlice q u hq.2.1 (intrinsicKernel S hss u hu)
    exact ⟨LogSpace r × U,inferInstance,inferInstance,inferInstance,inferInstance,
      productMap q u,cover,onto,isOfFinOrder_iff_torusCharacterWinding_zero
        q quotient u (productMap q u) cover onto (fun _ => rfl)⟩

end ComplexFiberBundle.Geometry.WeilCriterion.CentralProduct
end
