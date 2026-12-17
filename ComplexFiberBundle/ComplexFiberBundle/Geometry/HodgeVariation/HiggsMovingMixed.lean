import ComplexFiberBundle.Geometry.HodgeVariation.HiggsMovingJet
import ComplexFiberBundle.Geometry.HodgeVariation.GeometricHiggsVariation

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {j : CurveAtlas S κ} [IsTopologicalGroup G] {Q : Parameter}

set_option maxHeartbeats 2400000

namespace MovingFrames
open BundleTypes

variable {r : Q.Pts → Subtype (stablePair A j.e H e F)}
  {f : Frames Q (fun _ => P) κ Z} {γ : ℂ → Q.Pts} {t : ℂ}
  (M : MovingFrames (j := j) r f (γ t)) (pr : Principal A D H)


open ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

variable [FiniteDimensional ℂ Z] [T2Space S] [CompactSpace S]
  (hc : ComplexSemisimple H e) (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t)
  {n : ℕ} (B : Module.Basis (Fin n) ℂ Z)
  {w : Q.Pts → Fiber F A j.e H e} {q : quadratic j}
  (hr : ∀ y, Quot.mk _ (r y) = (w y).val)
  (hq : IsFrameVariation (j := j) hc w γ t q)

include hr hq in
theorem mixed_restriction (i : κ × ℂ) (z : ℂ) (hz : z ∈ (M.l.e i).target) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    let H₀ := M.U.asPair pr hc (r (γ t)).property.1 B
    let J := M.frameJet pr hc hγ B
    (QuadraticInvariant.mixed H₀ J.tangent).val i z = q.val i.1 z := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  let J := M.frameJet pr hc hγ B
  refine (J.mixed_at i z hz).trans ?_
  change hc.chartKilling (M.U.table i z) (M.ψ i z) = _
  rw [M.U.table_eq hz,M.φ_eq]
  exact (hq r f hr M.family i.1 (i.2,γ t) z (M.domain i z hz)).2.symm

include hr hq in
theorem contraction (ξ : RealTangent j) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    let H₀ := M.U.asPair pr hc (r (γ t)).property.1 B
    let J := M.frameJet pr hc hγ B
    omegaB H₀ (thetaClass H₀ (M.refines.tangent ξ)) J.tangent =
      (1/2 : ℂ) * functional ξ q := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  let H₀ := M.U.asPair pr hc (r (γ t)).property.1 B
  let J := M.frameJet pr hc hγ B
  refine (J.contraction (QuadraticInvariant.mixed H₀ J.tangent) J.mixed_at _).trans ?_
  exact congrArg ((1/2 : ℂ) * ·) (M.refines.integral ξ
    (q := q) (r := QuadraticInvariant.mixed H₀ J.tangent) (M.mixed_restriction pr hc hγ B hr hq))

end MovingFrames
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
