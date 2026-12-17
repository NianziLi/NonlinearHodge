import ComplexFiberBundle.Geometry.HodgeVariation.HiggsPairComparison
import ComplexFiberBundle.Geometry.HodgeVariation.BeltramiRefinement
import ComplexFiberBundle.Geometry.HodgeVariation.GeometricHiggsHamiltonian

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

open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

variable {δ : Type*} {l : CurveAtlas S δ} {ρ : δ → κ}
    [FiniteDimensional ℂ Z] {n : ℕ}

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
theorem FrameGerm.original (R : Refines j l ρ) {i : δ} (hs : FrameGerm A (l.e i) u σ z a) :
    FrameGerm A (j.e (ρ i)) u σ z a := by
  obtain ⟨⟨hz,hp,ht,hf⟩,he⟩ := hs
  rw [R.inv i] at hp he
  exact ⟨⟨R.target i hz,hp,ht,hf⟩,he⟩

theorem compare_square (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (B : Module.Basis (Fin n) ℂ Z) (w : Fiber F A j.e H e)
    (r : Subtype (stablePair A j.e H e F)) (hr : Quot.mk _ r = w.val)
    (R : Refines j l ρ) (U : FramedAtlas A l H r.val)
    (i : δ) (z : ℂ) (hz : z ∈ (l.e i).target) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    (h2 (reference (U.asPair pr hc r.property.1 B))).val i z =
      (fiberQuadratic (j := j) pr hc w).val (ρ i) z := by
  change hc.chartKilling (U.table i z) (U.table i z) = _
  rw [U.table_eq hz]
  exact (fiberQuadratic_frame (j := j) pr hc w r hr ((U.frame i z hz).original R)).symm

variable [T2Space S] [CompactSpace S]

theorem compare_hamiltonian (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (B : Module.Basis (Fin n) ℂ Z) (w : Fiber F A j.e H e)
    (r : Subtype (stablePair A j.e H e F)) (hr : Quot.mk _ r = w.val)
    (R : Refines j l ρ) (U : FramedAtlas A l H r.val) (ξ : RealTangent j) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    phiMu (U.asPrincipal pr hc B) (R.tangent ξ)
      (Quot.mk _ (reference (U.asPair pr hc r.property.1 B))) =
      fiberHamiltonian pr hc ξ w := by
  exact congrArg ((1/4 : ℂ) * ·) (R.integral ξ (compare_square pr hc B w r hr R U))

/-- Every actual class has a reference object of the deformation complex,
on the same total space with exactly the original action and projection.
The comparison of Hamiltonians is simultaneous for all Beltrami classes. -/
theorem principalHiggsComparison (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (w : Fiber F A j.e H e) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    ∃ r : Subtype (stablePair A j.e H e F), Quot.mk _ r = w.val ∧
      ∃ (l : CurveAtlas S (κ × ℂ)) (R : Refines j l Prod.fst)
        (U : FramedAtlas A l H r.val), ∀ (n : ℕ) (B : Module.Basis (Fin n) ℂ Z),
        let P₀ := U.asPrincipal pr hc B
        let H₀ := U.asPair pr hc r.property.1 B
        P₀.π = A.π ∧ (∀ p g, P₀.act p g = A.R g p) ∧
        (∀ g, (hc.groupFrame B).Ad g = (adjointAt H e g).toLinearMap) ∧
        (∀ i z, z ∈ (l.e i).target →
          FrameGerm A (j.e i.1) r.val (U.σ i) z (H₀.phi i z) ∧
          (h2 (reference H₀)).val i z = (fiberQuadratic (j := j) pr hc w).val i.1 z) ∧
        ∀ ξ : RealTangent j, phiMu P₀ (R.tangent ξ) (Quot.mk _ (reference H₀)) =
          fiberHamiltonian pr hc ξ w := by
  obtain ⟨r,hr,l,R,⟨U⟩⟩ := fiber_refinement (j := j) w
  refine ⟨r,hr,l,R,U,?_⟩
  intro n B
  refine ⟨rfl,fun _ _ => rfl,hc.groupFrame_adj B,?_,
    compare_hamiltonian (j := j) pr hc B w r hr R U⟩
  intro i z hz
  refine ⟨?_,compare_square (j := j) pr hc B w r hr R U i z hz⟩
  change FrameGerm A (j.e i.1) r.val (U.σ i) z (U.table i z)
  rw [U.table_eq hz]
  exact (U.frame i z hz).original R

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
