import ComplexFiberBundle.Geometry.HodgeVariation.JointRowTransition
import ComplexFiberBundle.Geometry.HodgeVariation.OrbitPullbackReading
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
open TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


namespace Coordinates
variable (C : Coordinates A H e D) (hg : ComplexSemisimple H e)
    {p : FixedTensor ν (ℂ × Z) Z} (hn : C.Normal P p)
    (M : HitchinConnection P D)

open CompactJet Exponential.UnitSection
open MeasureTheory
variable {α : Type} [Fintype α] {W : α → Set ℂ} {μ : ∀ a, Measure (W a)} {n : ℕ}
    (i : α → ι) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ W a)
    (hf : ∀ (V : TangentField j) (r : FrameTerm D (fieldSymbol V)),
      ∃ X : fields A, ∀ i z, z ∈ (j.e i).target →
        C.field X.val i z = (V.v i z,C.τ.symm (r.val i z)))

/-- Smooth orbit velocities in the complete set of chart measurements. -/
def smoothVelocities (p : FixedTensor ν (ℂ × Z) Z) (i : α → ι)
    (μ : ∀ a, Measure (W a)) (n : ℕ) : Set (FullArray Z μ n) :=
  {y | ∃ X : fields A,
    FullRows i y (readValue C (C.coefficient P) (fixedOrbit A p X))}

include hg hn hf in
theorem gauge_realization (s t : jointCycles P)
    (he : (jointGauges P).mkQ s = (jointGauges P).mkQ t) :
    ∃ X : fields A, ∀ k z, z ∈ (j.e k).target →
      readValue C (C.coefficient P) (fixedOrbit A p X) k z = C.jointRead M (s - t) k z := by
  obtain ⟨m,b,a,h,h'⟩ := s.property
  obtain ⟨m',b',a',g,g'⟩ := t.property
  have hs : readJet M (writeJet M h) = s := (read_write M h).trans (Subtype.ext h'.symm)
  have ht : readJet M (writeJet M g) = t := (read_write M g).trans (Subtype.ext g'.symm)
  have hh : PrincipalPullback (writeJet M h) (writeJet M g) := by
    rw [pullback_iff_frameIso M,← gauge_iff_frameIso M,hs,ht,← sameClass_iff]
    exact he
  obtain ⟨V,r,hp⟩ := hh
  obtain ⟨X,hX⟩ := hf V r
  refine ⟨X,fun k z hz => ?_⟩
  rw [C.read_of_pullback hg hn (writeJet M h) (writeJet M g) V r hp X hX k z hz]
  change ((m.v k z - m'.v k z,C.τ.symm ((b.val k z - m.v k z • M.A k z) -
    (b'.val k z - m'.v k z • M.A k z))), C.τ.symm (a.val k z - a'.val k z)) =
    ((s.val.1 k z - t.val.1 k z,C.τ.symm ((s.val.2.1 k z - t.val.2.1 k z) -
    (s.val.1 k z - t.val.1 k z) • M.A k z)),C.τ.symm (s.val.2.2 k z - t.val.2.2 k z))
  rw [h',g']
  refine Prod.ext (Prod.ext rfl (congrArg C.τ.symm ?_)) rfl
  rw [sub_smul]
  abel

include hg hn hf hw in
theorem smooth_gauge (σ : jointCycles P →ₗ[ℂ] FullArray Z μ n)
    (hσ : ∀ s, FullRows i (σ s) (C.jointRead M s)) (s t : jointCycles P)
    (he : (jointGauges P).mkQ s = (jointGauges P).mkQ t) :
    σ s - σ t ∈ C.smoothVelocities (P := P) p i μ n := by
  obtain ⟨X,hX⟩ := C.gauge_realization hg hn M hf s t he
  rw [← map_sub]
  refine ⟨X,?_⟩
  intro a r
  filter_upwards [hσ (s - t) a r] with z hz
  refine hz.trans (spatial_congr ?_ (dirs r))
  filter_upwards [(j.e (i a.1)).open_target.eventually_mem (hw a.1 z.property)] with w h
  exact congrArg (projection Z a.2) (hX (i a.1) w h).symm

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
