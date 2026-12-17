import ComplexFiberBundle.Geometry.HodgeVariation.HiggsAmbientEvaluation
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsAmbientDescent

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
set_option maxHeartbeats 2400000

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open Metric
open scoped Classical

variable {j : CurveAtlas S κ} {k : κ} {i : ι}

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsEquation
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHilbert
open Hilbert

variable {δ : Type*} {l : CurveAtlas S δ} {ρ : δ → κ} {n : ℕ}
  [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
  [T2Space S] [CompactSpace S]
  (pr : Principal A D H) (hc : ComplexSemisimple H e)
  (hu : fixedPair A H e F u) (R : Refines j l ρ) (U : FramedAtlas A l H u)
  (B : Module.Basis (Fin n) ℂ Z) {s : Finset (Disc l)} (hs : Covers s)
  (D₀ : Samples l) (ξ : RealTangent j) (w : Fiber F A j.e H e)
  (r : Subtype (stablePair A j.e H e F)) (hr : Quot.mk _ r = w.val)

include R hr in
omit [T2Space S] [CompactSpace S] in
theorem displacement_center (U : FramedAtlas A l H r.val) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    displacement pr hc U B 0 r.property.1 R w r hr = 0 := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change U.coeff r.val - U.table = 0
  rw [U.coeff_center,sub_self]

include R hr in
theorem all_configurations (U : FramedAtlas A l H r.val)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    let P₀ := U.asPrincipal pr hc B
    let H₀ := U.asPair pr hc r.property.1 B
    ∀ T : Evaluations P₀ V,
    AllDirections H₀ T D₀ (R.tangent ξ) ∧
    extension H₀ T D₀ (R.tangent ξ) 0 = fiberHamiltonian pr hc ξ w ∧
    ∀ (y : Fiber F A j.e H e) (a : Subtype (stablePair A j.e H e F))
      (ha : Quot.mk _ a = y.val) (β : forms P₀.adjoint star),
      extension H₀ T D₀ (R.tangent ξ)
        (T.incl (displacement pr hc U B β r.property.1 R y a ha)) =
      fiberHamiltonian pr hc ξ y := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  intro P₀ H₀ T
  refine ⟨all_directions H₀ T D₀ (R.tangent ξ),?_,?_⟩
  · have h := extension_actual pr hc r.property.1 R U B D₀ ξ w r hr T 0
    rw [displacement_center pr hc R B w r hr U,map_zero] at h
    exact h
  · intro y a ha
    exact extension_actual pr hc r.property.1 R U B D₀ ξ y a ha T

include hr in
/-- Every chosen central representative has an atlas of frames and every
such atlas gives the completed-space formula. The last quantifiers range
over the actual quotient and every representative of every class. -/
theorem sobolev_hamiltonian [ConnectedSpace S] :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    (∃ l : CurveAtlas S (κ × ℂ), Refines j l Prod.fst ∧
      Nonempty (FramedAtlas A l H r.val)) ∧
    ∀ (l : CurveAtlas S (κ × ℂ)) (R : Refines j l Prod.fst)
      (U : FramedAtlas A l H r.val) (n : ℕ) (B : Module.Basis (Fin n) ℂ Z),
    let P₀ := U.asPrincipal pr hc B
    let H₀ := U.asPair pr hc r.property.1 B
    (∃ s : Finset (Disc l), Covers s) ∧ Nonempty (Samples l) ∧
    ∀ (s : Finset (Disc l)) (hs : Covers s) (D₀ : Samples l) (ξ : RealTangent j),
      let T := sobolev P₀ hs
      AllDirections H₀ T D₀ (R.tangent ξ) ∧
      extension H₀ T D₀ (R.tangent ξ) 0 = fiberHamiltonian pr hc ξ w ∧
      ∀ (y : Fiber F A j.e H e) (a : Subtype (stablePair A j.e H e F))
        (ha : Quot.mk _ a = y.val) (β : forms P₀.adjoint star),
        extension H₀ T D₀ (R.tangent ξ)
          (embed P₀ s (displacement pr hc U B β r.property.1 R y a ha)) =
        fiberHamiltonian pr hc ξ y := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  refine ⟨atlas_for_representative (j := j) w r hr,?_⟩
  intro l R U n B P₀ H₀
  refine ⟨Disc.cover l,samples_exist l,?_⟩
  intro s hs D₀ ξ
  exact all_configurations pr hc R B D₀ ξ w r hr U (sobolev P₀ hs)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
