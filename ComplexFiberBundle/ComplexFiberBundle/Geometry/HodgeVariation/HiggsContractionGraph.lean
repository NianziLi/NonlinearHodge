import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyClosure
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsMovingHamiltonian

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
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

variable [FiniteDimensional ℂ Z] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {γ : ℂ → Q.Pts} {t : ℂ}

open FamilyParam

variable (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (ξ : RealTangent j) (C : GeometricChart (fixed F A j.e H e))

/-- The actual triples of chart point, velocity and symplectic contraction.
Only moving-frame data of the family and the Dolbeault pairing are used. -/
def contractionTriples (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (ξ : RealTangent j) (C : GeometricChart (fixed F A j.e H e)) : Set (Triples C) :=
  letI := hc.chartRing
  letI := hc.chartAlgebra
  {p | ∃ (Q : Parameter) (w : Q.Pts → Fiber F A j.e H e)
      (γ : ℂ → Q.Pts) (t : ℂ) (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t)
      (b : ℂ → C.D.Pts),
    (∀ᶠ s in 𝓝 t, C.c (b s) = w (γ s)) ∧
    b t = p.1.1 ∧ HasDerivAt (fun s => (b s).val) p.1.2 t ∧
    ∃ (r : Q.Pts → Subtype (stablePair A j.e H e F)) (f : Frames Q (fun _ => P) κ Z),
      (∀ y, Quot.mk _ (r y) = (w y).val) ∧
      ∃ (M : MovingFrames (j := j) r f (γ t)) (n : ℕ) (B : Module.Basis (Fin n) ℂ Z),
        let H₀ := M.U.asPair pr hc (r (γ t)).property.1 B
        let J := M.frameJet pr hc hγ B
        p.2 = omegaB H₀ (thetaClass H₀ (M.refines.tangent ξ)) J.tangent}

theorem triple_value (x : C.D.Pts) (v : Coord C.D.dim) (d : ℂ)
    (hp : ((x,v),d) ∈ contractionTriples pr hc ξ C) :
    d = fderiv ℂ (chartPull C (fiberHamiltonian pr hc ξ)) x.val v := by
  obtain ⟨Q,w,γ,t,hγ,b,hb,hx,hv,r,f,hr,M,n,B,hd⟩ := hp
  have hw : fixed F A j.e H e Q w := ⟨r,hr,f,M.family⟩
  have hy : w (γ t) ∈ range C.c := ⟨b t,hb.self_of_nhds⟩
  obtain ⟨_,q,⟨_,h⟩,_⟩ := moving_family_hamiltonian (j := j) pr hc w hw hγ ⟨C,hy⟩
  have ha := ((h r f hr M n B ξ).2.2.2 C hy).2 b hb
  change b t = x at hx
  have hev : deriv (fun s => (b s).val) t = v := hv.deriv
  rw [← hx,← hev]
  exact hd.trans ha.2.2

theorem triple_exists {w : Q.Pts → Fiber F A j.e H e}
    (hw : fixed F A j.e H e Q w) (x : C.D.Pts) (hx : FullAt (P := Q) C w x)
    (v : Coord C.D.dim) :
    ((x,v),fderiv ℂ (chartPull C (fiberHamiltonian pr hc ξ)) x.val v) ∈
      contractionTriples pr hc ξ C := by
  obtain ⟨γ,b,hγ,hb,hx,hv⟩ := hx v
  have hy : w (γ 0) ∈ range C.c := ⟨b 0,hb.self_of_nhds⟩
  obtain ⟨⟨r,f,hr,⟨M⟩⟩,q,⟨_,h⟩,_⟩ := moving_family_hamiltonian (j := j)
    pr hc w hw hγ ⟨C,hy⟩
  let B := Module.finBasis ℂ Z
  refine ⟨Q,w,γ,0,hγ,b,hb,hx,hv,r,f,hr,M,_,B,?_⟩
  have he := (((h r f hr M _ B ξ).2.2.2 C hy).2 b hb).2.2
  change _ = fderiv ℂ (chartPull C (fiberHamiltonian pr hc ξ)) (b 0).val
    (deriv (fun s => (b s).val) 0) at he
  rw [hx,hv.deriv] at he
  exact he.symm

/-- Closure of the true contraction graph determines the differential
even at a branch value of the covering family. -/
theorem contraction_graph (x : C.D.Pts) (hx : Covered C x)
    (v : Coord C.D.dim) (d : ℂ) :
    ((x,v),d) ∈ closure (contractionTriples pr hc ξ C) ↔
      d = fderiv ℂ (chartPull C (fiberHamiltonian pr hc ξ)) x.val v := by
  have hd := derivative_continuous C _ (fiberHamiltonian_diff pr hc ξ C)
  refine ⟨value_of_closure hd (triple_value pr hc ξ C),?_⟩
  rintro rfl
  exact closure_value (fixed_stable F A j.e H e) hd
    (fun _ _ hw => triple_exists pr hc ξ C hw) hx v

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
